"""Closed C8 lines. Check the whole stream before any case selects events."""
from __future__ import annotations

from collections import Counter

from TestsU3B import oracle as wire
from TestsU3B.oracle import BOOL, NAT, POS, Union, enum, rec
from TestsU7.machine import check, same
from TestsU7.reference import J, canonical

MARKER = b'not-for-events'
ROUTES = ('health', 'me', 'lookup', 'matches', 'catalog', 'entry', 'bundle', 'check')
WORKER_WORDS = {'certificates', 'certificate', 'worker'}
REFUSALS = {'kernel_rejected', 'challenge_mismatch', 'forbidden_axiom'}
# U10 D2/D4/D5 do not close the cause vocabulary or spell every 'why'.
WORD = wire.string('reason', 1, 65536, 'lost', extra=lambda s: bool(s.strip()))
CAUSES = wire.Array(WORD, 0, wire.MAX_INT)

# C8's store diagnostics: U4 tables C00d, V04c, E-A19.
OP = enum('open_root', 'open_directory', 'mkdir', 'create_file', 'read_file', 'stat', 'read', 'write',
          'sync_file', 'close', 'publish_rename', 'publish_link', 'unlink_temp', 'replace_current',
          'sync_directory', 'lock', 'entropy')
STORE_ERROR = Union('tag', {
    **{t: rec(dict(tag=enum(t))) for t in (
        'invalid', 'caller_reference', 'missing_entry', 'missing_row', 'revision_conflict', 'stale_basis',
        'idempotency_mismatch', 'duplicate', 'owner_rejected', 'entropy_unavailable', 'collision_exhausted',
        'store_locked', 'exists', 'closed', 'unavailable')},
    'overflow': rec(dict(tag=enum('overflow'), field=WORD)),
    'busy': rec(dict(tag=enum('busy'), resource=enum('queue_commands', 'queue_retained_bytes', 'queue_reply_bytes',
                                                     'batch_commands', 'batch_retained_bytes', 'cursor_handles',
                                                     'cursor_bytes', 'pinned_bytes', 'tail_operations', 'tail_bytes',
                                                     'driver_reply', 'model_paused'))),
    'corrupt': rec(dict(tag=enum('corrupt'), stage=enum('reference', 'node', 'length', 'digest', 'generic_envelope',
                                                       'expected_kind', 'payload', 'graph', 'current'))),
    'unsupported': rec(dict(tag=enum('unsupported'), declaration=Union('class', {
        k: rec({'class': enum(k), 'value': NAT if k == 'version' else WORD})
        for k in ('format', 'kind', 'version', 'feature')}))),
    'unsupported_filesystem': rec(dict(tag=enum('unsupported_filesystem'), profile=enum('rename-noreplace', 'link-unlink'))),
    'io': rec(dict(tag=enum('io'), operation=OP, cause=enum('errno', 'retryExhausted', 'noProgress', 'alreadyClosed')),
              dict(errno=NAT, secondary=rec(dict(operation=OP, errno=NAT))),
              lambda d: ('errno' in d) == (d['cause'] == 'errno')),
    'stopped': rec(dict(tag=enum('stopped'), status=enum('known_not_committed', 'indeterminate'))),
})


def request_fields(e: J) -> bool:
    route, status, code = e.get('route'), e.get('status'), e.get('code')
    checked = route == 'check' and status == 200
    if any((k in e) != checked for k in ('verification', 'program_ms', 'certificate_ms')):
        return False
    if ('caller_id' in e) != ('credential_id' in e) or ('cause' in e) != (status == 500):
        return False
    granted = route not in (None, 'health') or code == 'unknown_route'
    if ('caller_id' in e) != granted:
        return False
    if status is None:
        return not e['sent'] and code is None
    if route is None:
        return (status, code) in ((400, 'malformed'), (413, 'too_large'), (401, 'unauthorized'), (404, 'unknown_route'))
    if status == 200:
        return code == 'ok'
    return status != 401 and code in wire.COMMON_ERRORS.get(status, ()) + wire.ROUTES[route].errors.get(status, ())


SCHEMAS = {
    'start': rec(dict(version=wire.LABEL)),
    'listening': rec(dict(port=POS), refinement=lambda e: e['port'] <= 65535),
    'ready': rec(dict(ms=NAT)),
    'request': rec(dict(body_bytes=NAT, reply_bytes=NAT, us=NAT, sent=BOOL), dict(
        status=POS, code=WORD, route=enum(*ROUTES), cause=STORE_ERROR,
        caller_id=wire.regex('caller', '[0-9a-f]{32}', 'a' * 32),
        credential_id=wire.regex('credential', '[0-9a-f]{12}', 'b' * 12),
        verification=enum('kernel_certificate', 'compiled_evaluation', 'failed'), program_ms=NAT, certificate_ms=NAT),
        request_fields),
    'keys': rec(dict(usable=BOOL)), 'reply': rec(),
    'damaged': rec(dict(what=enum('archive', 'piece', 'certificate'), why=enum('missing', 'kind', 'io', 'size', 'digest', 'form'))),
    'checker': rec(dict(why=enum('missing', 'time', 'signal', 'status', 'output', 'sandbox'))),
    'certificates': rec(dict(usable=BOOL, causes=CAUSES), refinement=lambda e: e['usable'] == (not e['causes'])),
    'certificate': rec(dict(why=WORD, causes=wire.Array(WORD, 1, wire.MAX_INT)),
                       refinement=lambda e: (e['why'] == 'refused') == bool(REFUSALS.intersection(e['causes']))),
    'worker': rec(dict(why=WORD)), 'trouble': rec(dict(errno=POS)),
    'stopping': rec(), 'stopped': rec(dict(cut=NAT)), 'stalled': rec(),
    'failed': rec(dict(what=enum('events file', 'ready file', 'key file', 'workers', 'store', 'signals',
                                'port', 'accept', 'thread', 'poisoned', 'close', 'exception')),
                  dict(errno=POS, error=STORE_ERROR, detail=wire.NOTE),
                  lambda e: len({'errno', 'error', 'detail'}.intersection(e)) <= 1),
}


def service_end(rows: list[J]) -> J:
    # C8: at any time behind start, even after C9's terminal line.
    return next((e for e in reversed(rows) if e['event'] not in WORKER_WORDS), {})


def account(rows: list[J], counts: Counter[str]) -> None:
    # C8 gives no request ids. For an uncut, lossless stop, bound the counts
    # across concurrent requests. Launch uses D3's nonzero default. E5 can
    # replace an outcome after a worker has already spoken with 500 or 503.
    end = service_end(rows)
    if end.get('event') != 'stopped' or end['cut'] or any('lost' in e for e in rows):
        return
    requests = [e for e in rows if e['event'] == 'request']
    checks = [e for e in requests if e.get('route') == 'check']
    outcomes = Counter(e.get('verification') for e in checks)
    errors = Counter(e.get('status') for e in checks)
    refused = sum(e['event'] == 'certificate' and e['why'] == 'refused' for e in rows)
    check(refused >= outcomes['failed'], 'D4 missing refusal')
    check(counts['certificate'] - refused >= outcomes['compiled_evaluation'], 'D4 silent fallback')
    check(counts['checker'] <= errors[500], 'B4 checker without failed program')
    check(counts['certificate'] + counts['checker'] <= outcomes['failed'] + outcomes['compiled_evaluation']
          + errors[500] + errors[503], 'D4 too many checker or certificate events')
    check(counts['worker'] <= outcomes['compiled_evaluation'] + errors[500] + errors[503],
          'D5 worker loss without interrupted order')
    # D4 'lost' names the end of the worker, not a slow or failed certificate.
    lost = sum(e['event'] == 'certificate' and 'lost' in e['causes'] for e in rows)
    zero = sum(e.get('verification') == 'compiled_evaluation' and e['certificate_ms'] == 0 for e in checks)
    check(lost <= counts['worker'], 'D5 unreported worker loss')
    check(lost <= zero + errors[500] + errors[503], 'E6 certificate time after worker loss')
    check(counts['damaged'] <= sum(e.get('route') == 'bundle' and e.get('status') == 500 for e in requests),
          'U8 C2/U10 F3 damage without a failed transfer')


def exact(rows: list[J], *markers: bytes) -> None:
    counts: Counter[str] = Counter()
    for e in rows:
        check(isinstance(e, dict) and isinstance(e.get('event'), str), 'C8 expected an event object')
        kind = e['event']
        text = canonical(e)
        for marker in (MARKER, *markers):
            check(marker not in text, 'C8 marker escaped into ' + kind)
        check(kind in SCHEMAS, 'C8 event kind')
        check(wire.NAT.accepts(e.get('at_ms')), 'C8 at_ms')
        check('lost' not in e or POS.accepts(e['lost']), 'C8 lost is a positive count')
        fields = {k: v for k, v in e.items() if k not in ('event', 'at_ms', 'lost')}
        schema = SCHEMAS[kind]
        check(wire.typed(schema, fields) and not wire.unknown_members(schema, fields) and wire.refined(schema, fields),
              f'C8 {kind} members, types or values')
        counts[kind] += 1
        if kind in ('certificates', 'worker'):
            check(counts[kind] <= 2, 'U10 D2/D5 more than two ' + kind + ' events')
        if kind in WORKER_WORDS or kind in ('checker', 'damaged'):
            check(counts['start'] == 1, 'C8 ' + kind + ' without a unique start')
        if kind in ('checker', 'damaged'):
            for end in ('failed', 'stalled', 'stopped'):
                check(not counts[end], 'C8 ' + kind + ' after ' + end)
    account(rows, counts)


def service_kinds(rows: list[J]) -> list[str]:
    return [e['event'] for e in rows if e['event'] not in WORKER_WORDS]


def lifecycle(rows: list[J]) -> None:
    exact(rows)
    kinds = service_kinds(rows)
    same(kinds[:3], ['start', 'listening', 'ready'], 'C8 launch order')
    # Finishing a begun request can itself produce events after stopping (C9).
    same(kinds[-1], 'stopped', 'C8 last event')
    # Only account()'s matched alarms can accompany the request lines.
    operations = {'request'}
    if not service_end(rows)['cut'] and not any('lost' in e for e in rows):
        operations.update(('checker', 'damaged'))
    same([k for k in kinds if k not in operations], ['start', 'listening', 'ready', 'stopping', 'stopped'],
         'C8 multiplicity')
