"""Use the public V00 driver before and after serve; never inspect private store files."""
from __future__ import annotations

import json
import time
from collections.abc import Iterator

from TestsU4.candidates import Candidates
from TestsU4.model import World
from TestsU4.oracle import configure, target
from TestsU4N.binding import Trial
from TestsU7.live import (CALLER, CATALOG, ENTRY, HEALTH, LOOKUP, MATCHES, SECOND,
                          STORE, TOKEN, Case, Run, launch, request)
from TestsU7.machine import check, same
from TestsU7.reference import J, canonical, keyfile


class Founder(World):
    # U4 uses the label "founder". A2 requires a 32-hex identifier.
    def stage_record(self, kind: str, p: J) -> J:
        if 'caller_id' in p:
            p = dict(p, caller_id=CALLER)
        return super().stage_record(kind, p)

    def context(self, route: str, body: bytes, *, caller: str = CALLER, credential: str = 'credential',
                query: bytes = b'', route_captures: dict[str, str] | None = None) -> J:
        return super().context(route, body, caller=caller, credential=credential,
                               query=query, route_captures=route_captures)


def driver(r: Run) -> Trial:
    return Trial(r.exe, r.home, r.home / 'unused', r.home, timeout=45)


def seed(r: Run) -> list[J]:
    r.state.mkdir(mode=0o700)
    entries = []
    with driver(r).session(r.state / STORE, record=False) as session:
        w = Founder(session, store_id=STORE, founder=CALLER)
        facts = Candidates(w)
        refs = facts.descriptors()
        w.batch([{'type': 'provision', 'caller_id': CALLER, 'record': ref} for ref in refs])
        for name, rev, extra in [('a', 1, True), ('b', 1, False), ('c', 1, False), ('a', 2, True)]:
            ts = [target('shared', 1)] + ([target('other', rev + 1)] if extra else [])
            draft = facts.draft(name, rev, checker=extra, targets=ts)
            w.batch([facts.admit(draft)])
            entries.append(draft.entry)
        w.close()
    r.keys.write_bytes(keyfile(TOKEN, CALLER, STORE))
    r.keys.chmod(0o600)
    return entries


def bundle(item: J) -> J:
    archive = item['archive']
    return dict(sha256=archive['sha256'], packed_bytes=archive['bytes'], unpacked_bytes=item['unpacked_bytes'],
                path='/v1/bundles/' + archive['sha256'])


def describe(item: J, full: bool = False) -> J:
    shown = {k: item[k] for k in ('id', 'revision', 'title', 'claim', 'subject', 'targets', 'toolchain', 'licence_spdx', 'terms')}
    shown.update(kind=item['entry_kind'], has_checker='checker' in item)
    if full:
        shown.update(bundle=bundle(item), admitted_ms=item['admitted_ms'])
        if 'checker' in item:
            shown['checker'] = item['checker']
    return shown


def pages(r: Run) -> None:
    old, b, c, latest = seed(r)
    with launch(r, init=False) as srv, srv.connect() as client:
        same(client.ask(HEALTH)['catalog_revision'], 4, 'L10 revision counts all admissions')
        same(client.ask(ENTRY + b'a'), describe(latest, True), 'L10 latest')
        same(client.ask(ENTRY + b'a?revision=1'), describe(old, True), 'L10 older')
        client.ask(ENTRY + b'a?revision=3', 404, 'unknown_entry')
        first = client.ask(CATALOG + b'?limit=1')
        cur = first.pop('next_cursor').encode()
        same(first, {'catalog_revision': 4, 'entries': [describe(latest)]}, 'L10 catalog first')
        client.ask(MATCHES + b'?cursor=' + cur, 400, 'malformed')
        same(client.ask(CATALOG + b'?cursor=' + cur + b'&limit=1000'),
             {'catalog_revision': 4, 'entries': [describe(b), describe(c)]}, 'L10 catalog rest')
        hit = client.ask(LOOKUP + b'?limit=1', body=b'{"spec_id":"shared"}')
        matches = hit['other_matches'].pop('next_cursor').encode()
        same(hit, dict(entry='a', revision=2, bundle=bundle(latest), outcome='hit',
                       other_matches={'count': 3, 'items': [dict(id='a', revision=1)]}), 'L1–3 hit')
        client.ask(CATALOG + b'?cursor=' + matches, 400, 'malformed')
        same(client.ask(MATCHES + b'?limit=2&cursor=' + matches),
             {'count': 3, 'items': [dict(id=x, revision=1) for x in ('b', 'c')]}, 'L8 matches rest')
        # Same revision, different targets. This hit must not be turned into demand.
        digest = target('other', 2)['statement_digest']
        cross = dict(spec_id='shared', statement_digest=digest)
        hit = client.ask(LOOKUP, body=canonical(cross))
        same(hit, dict(entry='a', revision=1, bundle=bundle(old), outcome='hit',
                       other_matches={'count': 0, 'items': []}), 'L1 different targets')
        miss = dict(**cross, artifact_sha256=b['subject']['artifact_sha256'])
        result = client.ask(LOOKUP, 404, 'miss', body=canonical(miss))
        by_key = {'spec_id': [('a', 2), ('a', 1), ('b', 1), ('c', 1)],
                  'artifact_sha256': [('b', 1)], 'statement_digest': [('a', 1)]}
        same(result['keys'], [dict(key=k, value=miss[k], matched_count=len(v),
                                   matched=[dict(id=n, revision=i) for n, i in v]) for k, v in by_key.items()],
             'L3 miss lists by key')
        same(result['row']['state'], 'queued', 'new miss')
        same(client.ask(LOOKUP, 404, 'miss', body=canonical(miss))['row'], result['row'], 'miss coalesced')
    with launch(r, init=False) as srv, srv.connect() as client:
        client.ask(MATCHES + b'?cursor=' + matches, 400, 'malformed')
        client.ask(CATALOG + b'?cursor=' + cur, 400, 'malformed')


def recorded(r: Run) -> None:
    initial = r.init()
    caller, store = initial['caller_id'], initial['store_id']
    body = b' \r\n{ "spec_id" : "sh\\u0061pe" }\t'
    with launch(r, init=False) as srv, srv.connect() as c:
        c.ask(LOOKUP, 400, 'empty_query', body=b'{}')
        c.send(request(LOOKUP + b'?limit=7', body=body[:-1], length=len(body), expect=True))
        c.interim()
        r.install(SECOND)
        time.sleep(.025)
        start = time.time_ns() // 1000000
        c.send(body[-1:])
        miss = c.receive(404, 'lookup', 'miss')
        end = time.time_ns() // 1000000
        same(miss['keys'], [dict(key='spec_id', value='shape', matched=[], matched_count=0)], 'W normalized key')
        c.ask(status=401, code='unauthorized')
        c.ask(key=SECOND)
    with driver(r).session(r.state / store, record=False) as session:
        session.send(configure()).ok()
        session.send({'op': 'open'}).ok()
        pin = '9' * 32
        session.send({'op': 'pin', 'pin': pin}).ok()

        def data(ref: J) -> bytes:
            answer = session.send(dict(op='read-object', pin=pin, reference=ref))
            return answer.bodies[answer.ok()['data']]

        items = session.send(dict(op='read', pin=pin, caller=caller, filter={}, collection='requests')).ok()['items']
        same(len(items), 1, 'C4 no other record on refusal or retry')
        audit = items[0]['payload']
        same((audit['caller_id'], audit['principal'], audit['credential_id']),
             (caller, caller, TOKEN[6:18].decode()), 'A4 one reading')
        same(data(audit['scope']), b'{"format":"fvapi.scope.v1","role":"founder"}', 'A6 scope')
        same(data(audit['policy']), b'{"feeds_library":true,"format":"fvapi.policy.v1","retained":true}', 'A6 policy')
        check(start <= audit['received_ms'] <= end, 'C6 received_ms outside final byte to reply')
        same((audit['status'], audit['outcome'], audit['route']), (404, 'miss', 'lookup'), 'P11 audit')
        content = json.loads(data(audit['content']))['payload']
        same((content['caller_id'], content['route'], content['body_mode']), (caller, 'lookup', 'json'), 'P10 context')
        same(data(content['captures']), b'{"format":"fvapi.captures.v1"}', 'C6 captures')
        same(data(content['query']), b'limit=7', 'C6 query')
        same(data(content['body']), body, 'C6 body spelling')
        session.send({'op': 'release', 'pin': pin}).ok()
        session.send({'op': 'close'}).ok()


def cases() -> Iterator[Case]:
    yield Case('store.pages', 'C4/L1–L10', 'wrong revision, order, cross-target, miss rows, page context or restart', pages)
    yield Case('store.record', 'A4/A6/C5/C6', 'key changes during body; audit, timing and exact content after reopen', recorded)
