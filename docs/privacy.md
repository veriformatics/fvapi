# Operator blindness: a design and a proof plan

Status: research for a later phase. Nothing in this document is built, and fvapi promises nothing of the kind today: the operator can read every byte that a caller sends. The founder decides on § 9 before anything is built (`.agent/deferred.md` holds the row).

Goal (founder's words): "a proof that the operator cannot read sensitive request content while the library still learns".

## Short answer

1. The operator owns the machine and can change its program at any time. So no claim about the service can carry this goal. The claim must be about what leaves the caller's machine, whatever the service does. The client is open source and runs at the caller, so the caller can check such a claim.
2. For a lookup and for a check the caller does not need to send his question at all. He keeps a copy of the catalog, decides the lookup on his own machine and runs the checker there. This needs no new cryptography, and the proof is one that our tools can carry now.
3. After that, the operator still sees what the caller takes: which result, and which parts of its proof. A caller takes one part and not another because of his own statement, so this can tell the question. To hide it as well is possible in theory. It needs cryptography for which we found no measurement of this use, and it changes how results can be sold.
4. If the operator picks new library work because of a request, then something about that request has reached him. So "the library learns" and "nothing reaches the operator" cannot both hold for the same content. The sound form of the goal is: the operator learns what the caller releases, and nothing else.

## 1. Words

- **Operator** = whoever runs the service. He owns the hardware, the disks, the keys and the backups, and he can run any program there.
- **Content** = the statement or its digest, the hash of the caller's file, the input of a checker, the note, and which result was used for what.
- **Public part** = what goes into a run and is no secret here: the account, the settings, which commands the caller runs and when, the copy of the catalog that he starts with, and what the service answers. A claim here never hides it. § 8 says what it can tell. The number of requests and their sizes do not belong to it: that they are equal is for a claim to show.
- **View** = the requests that the operator receives, with their number, their order, their lengths and every byte. What this leaves out stands in § 5.
- **Release** = the caller decides, at that step, that the operator may have certain content.
- **Learns** = the operator chooses his library work because of requests. Hold fixed what else goes into his choice: what he knows from elsewhere, his rule and its random numbers. Then two views that are the same lead to the same choice. So where his choice depends on content, the view does too, and that part has to be released. A release can be less than the content: a count, or a value that opens only once several callers have sent it (M4). It does not have to be one caller's text.

## 2. What a caller sends today

| What | Route | Why the operator gets it today | Can it stay at the caller? |
|---|---|---|---|
| `spec_id`, `artifact_sha256`, `statement_digest` | lookup | He finds the entry. A miss becomes a row of the demand. | Yes: M1 |
| The input of a checker (up to 65,536 bytes) | check | His machine runs the checker. | Yes: M2 |
| The archive's hash, and the hash of each piece of an export | bundles | He delivers them. | Open: M3 |
| Statement, note and file hash of a proof request | requests | He reads them in order to prove them. | No: this is a release (M4) |
| Key, address, time | all | He knows who may ask, and he limits misuse. | Partly: M5 |
| The file itself, its code fingerprints, the names of its functions | none | He never gets them (`docs/contracts/U5-lookup.md` G1). | They stay there already. |
| The caller's challenge and his list of axioms | none | `verify` runs at the caller. | The text stays there already. Its digest goes out as a lookup key, and the pieces that `verify` asks for depend on it. |

A hash hides little. Whoever can guess the statement, or holds the public file, computes the same hash. The likely statements and files are a short list: published packages and the library's own entries.

The pieces matter. An entry can prove many statements, and each may have an export of its own (`docs/contracts/U8-bundles.md` B1). Today `verify` takes the export of the first target that has the caller's digest, piece by piece. So even two callers who take the same archive can show different questions by the pieces that follow.

## 3. Against whom

- **A1, the reader.** He reads all that the service receives, stores and logs, now or later. Someone who steals the disks is the same case.
- **A2, the active operator.** He also answers as he likes: another catalog for each caller, a delay, an error, chosen after he has seen the requests so far. He owns the hardware.
- **A3, the group.** A2 together with other callers or with a second firm that takes part.
- **L, the curious caller.** The other direction: a private delivery must not hand out more of the library than was released. The library's content is private (`Decisions` → Openness), and a proof leaves it in one way only (`Decisions` → Guidance).

The claims P1 to P6 are against A2, so they hold against A1. P7 is against L, for an operator who publishes honestly. What needs a second firm says so: it fails against A3.

## 4. Mechanisms

### M1. Decide the lookup offline

Two commands that never mix:

- **Sync** reads the whole catalog and keeps it. It takes no question, so what it sends cannot depend on one.
- **Lookup offline** opens no connection at all. It runs the rule that the service runs, a pure function with a proof (`docs/contracts/U5-lookup.md` L1–L3), over the copy. It says as of which catalog the answer holds. It never falls back to the network by itself.

What the catalog has today: for each entry the hash of its artifact, where it has one, and for each target `spec_id` and `statement_digest`. The rule's order needs the full targets, the revision and the id, and they are there. What is missing:

- the revisions that a newer one has replaced: the rule counts them, the catalog lists the newest one of each entry;
- the name of each bundle (hash and sizes): `entry` tells it today, one entry at a time.

Both are additive. The copy also has to say which revision is the newest one, because a near match goes by that one alone (`docs/contracts/U5-lookup.md` part G). A caller who has a key can already read all of this: revisions count from 1, so he can ask for each one. The rule "a request feeds the library" therefore rests on the client's default and on nothing stronger.

A miss stays at the caller. The library learns from it when he releases it (M4).

### M2. Run the checker offline

The bundle of an entry with a checker holds the checker's sources. The client builds the program and runs it on the caller's bytes, in a sandbox, without a network. The bundle does not prove that a ready program came from the sources beside it, so the caller builds it himself.

This is new. When a caller checks an answer of the service today, no code of an entry runs on his machine (`docs/contracts/U10-check.md` C1, `docs/contracts/U9-client.md` § 0). Offline, it does. So the client needs a sandbox for the build and for the run, and the packages that the sources need must already be on the machine.

The service makes the certificate for a verdict today. Offline, the client can try to make one and to check it against the entry's export. This can fail or take too long. Without a certificate the verdict keeps its label: compiled evaluation, which trusts the Lean compiler.

The service's own check stays as the convenient way for callers who do not mind.

### M3. Delivery without telling which

After M1 and M2 the operator sees which archive and which pieces a caller takes. Ways to hide this:

- **The whole set at once.** A caller who takes an archive takes all its exports too, at one time, whatever his question is. Then the requests for exports tell nothing more about the target than the archive does. The archive can still point to the statement. This is simple and belongs into the first step.
- **Take the whole library.** The view is the same for every choice. It gives the library away, so it fits a public library alone.
- **Private information retrieval alone.** The server computes over the whole library and does not learn which record was asked for. It does not protect the library: "we observe that the client in SimplePIR can retrieve an entire column of the database at once" [1]. Where a column holds several records, L gets them all.
- **One key per archive, evaluated blindly.** Every archive with its exports is encrypted under a key `F(s, name)`. The caller gets this value through an oblivious evaluation: "the client learns the PRF output without learning anything about the PRF private key, and the server learns neither the PRF input nor output" [2]. The operator counts evaluations and charges for them. He does not learn which result was opened.
- **Which encrypted archive the caller reads** still tells the choice. For a few archives he reads all of them. For many there are two ways: private retrieval of the encrypted records, or a mirror of the encrypted library at a second firm, which sees the choice but not the content and does not work with the operator (not against A3).

The blind key brings rules of its own:

- The name must be new for each revision. A key and content that are out cannot be called back. The operator does not see which entry is asked for, so he cannot refuse one of them while the secret is in use. He can leave an entry out of the next period, with a new secret.
- The operator could use another secret for one caller and so recognise him. The form with a proof (VOPRF) shows that the secret behind a certain public key was used. It does not show that every caller has the same public key. So the public key is published with the catalog's hash (P4), for the same period.
- Each encrypted archive must say, in a form that nobody can change, which archive, which revision and which period it belongs to. A cipher alone does not do this.
- What the operator sees of a sale must not differ within a group of entries that are to look alike: price, payment, receipt. A licence text inside the encrypted archive may differ. No receipt or recorded answer at the service may name the entry.
- A caller can pass on what he has opened. That is so today as well.

### M4. Release: how the library learns

- **By hand.** `fvapi request` is a release of exactly the statement, the hash and the note that the caller names. It stays as it is.
- **As a finished proof.** The caller's own agent proves the missing theorem, with a near match as its guide, and the caller then offers the package. The library learns the most useful thing, a proof instead of a wish. Admission asks the kernels alone (`Decisions` → Library work), so it does not matter who wrote the package. Terms for such contributions do not exist yet.
- **As a number.** The client reports "a local lookup found nothing", without a key, if the caller agrees. It tells the founder that something is missing and not what.
- **Once enough callers want the same.** Threshold reporting (STAR) opens a value when a set number of reports have the same one. It needs a second party for its randomness that does not work with the operator, and values that are hard to guess while they are reported. It tells the operator more than the result: "the aggregation server learning which clients share the same measurement — regardless of whether the measurement is kept hidden or not" [3]. One caller can send several reports, so the number is no number of people.
- **As sums.** The IETF's draft for private measurement runs with "a large set of clients and two aggregation servers" [4]. At least one of the two has to be honest. With a fixed list of questions it can count the demand for each of them. Used so, it does not find a new statement that several callers miss. The draft also allows other ways to count. We have not examined them for this use.

With one caller there is no crowd to hide in, so none of the last three gives him anything but the plain choice to send or not. With ten callers a count is possible, and a rare wish may still point to one of them. No data of ours says from which number on this changes.

### M5. Who asks

A relay of another firm can hide the caller's address. Oblivious HTTP lets a client ask "without that server being able to link those requests to the client or to identify the requests as having come from the same client, while placing only limited trust in the nodes used to forward the messages" [5]. The relay and the service must not be the same firm. It helps only if nothing in the request points to the caller: today his key does, and so do his rows and receipts. Tokens that cannot be linked (Privacy Pass [6]) could take the key's place. All this matters once the fact that a certain caller asks is itself sensitive.

### M6. Protected hardware

A trusted execution environment keeps the operator's other software out. Today's products do not promise to keep out the owner of the machine. AMD: "AMD does not plan to provide mitigations since physical vector attacks are out of scope for AMD SEV-SNP" [7]. The authors of TEE.fail read memory traffic of current Intel and AMD servers, and "it should cost you under $1000 to build a setup similar to ours" [8]; they name "no current mitigation besides separately ensuring physical security of the TDX-enabled server" [8]. fvapi's machine belongs to the operator. So this is no base for the claim.

On rented hardware the owner is another firm. That alone changes nothing: the operator still chooses the program, holds the service's keys and ends the encrypted connection. It would need three things more: a hosting firm that does not work with him; a program that the caller has approved, proved by a fresh attestation; and a channel that ends inside that program and is bound to the attestation. It can be looked at again for the compute endpoints (`Decisions` → Name + scope), where the caller's machine is too small for the work and M2 does not help.

### Left out

Computing on encrypted input: a Lean checker is no small circuit, and with M2 the input does not leave the caller's machine in the first place. The price is his own computing time. Noise that the operator adds to the demand himself: he has read the requests by then. Encrypting the store: it protects against a thief, not against the operator who holds the key.

## 5. Claims and where each proof lives

A run of the client is a series of commands on one machine, with what it keeps between them (its copy of the catalog, its cache). A `Service` is any function from the requests received so far to a reply, an error or a silence. So a claim over all services covers A2 and the answers that he chooses on the way. Where two series are compared, both meet the same service with the same random numbers.

| Claim | In words | Kind | Rests on |
|---|---|---|---|
| **P1 offline** | a lookup or a check offline starts no program that has a network and sends nothing, on every path, errors included | exact | nothing beyond § 7 |
| **P2 sync** | what a sync sends depends on the public part alone: it reads nothing that a question has left on this machine | exact | nothing beyond § 7 |
| **P3 release** | take two series of commands with the same public part. As long as both have released the same, the operator has received the same requests from both, and what the client keeps for its next request is the same | exact | nothing beyond § 7 |
| **P4 same catalog** | an offline answer names the hash of the whole catalog that it rests on: every revision with all that finds it, in one fixed form. A client that was given a checkpoint (this hash with its number or date) refuses any other catalog, and an older one, before it keeps it or fetches by it | exact, up to a collision of SHA-256 | a checkpoint from a place where the operator cannot give one caller another one |
| **P5 blind key** | the blinded element that the caller sends has the same distribution for every valid name | exact | fresh, uniform random numbers of the caller, none of them zero |
| **P6 blind reading** | no efficient operator tells two series of retrievals apart that have the same public part, the same number of retrievals and the same size classes. A later choice may depend on an earlier answer | computational | the scheme's own proof for such repeated use, at the parameters used |
| **P7 the library's side** | callers who work together and have k evaluations of one period open at most k archives of that period, but for a negligible probability | computational | an honest publisher, no other way to the secret or the content, a one-more assumption for the group, the cipher |

- **P1 and P2 are the easy ones, if the program is written for them.** An offline command gets no means to ask the network at all. A sync gets no question. Then both proofs are about the shape of the program.
- **P3 is the real statement.** `released` is a short reviewed function: for `request` the statement, the hash, the note and the key that keeps it from being filed twice; for `fetch` the entry with its revision, or the archive; for today's online `lookup` its keys; for an online `check` the input with the entry and its revision; for an offline command nothing. "As long as" matters: a client that sends first and asks for consent later must not pass. That the requests have the same number and lengths is part of what P3 says. It is no condition for it.
- **What exists.** Domain `Client` proves that each step to the outside world is one that is allowed after the steps before it, however a run ends (`FvapiSelf/Client.lean`, the claim over B, C, D1). That is a rule for one run. P3 compares two runs, over several commands, with the cache in between. The program that starts curl and repeats a failed question is tested today and not proved. P3 needs it inside the claim, or it names it as trusted.
- **What the view leaves out**: the time between two requests, the order of things that run side by side, a transfer that breaks off in the middle. The operator can see these. The offline commands avoid all three, since nothing goes out.
- **P4 shows that a caller uses the catalog of the checkpoint.** That all callers get the same checkpoint comes from the place where it is published. That the catalog is complete or right is not shown. A caller may choose to work with an older catalog: the answer names it. Against A2 this claim matters from the first day. A catalog made for one caller, with one entry in it, tests one guess: does he fetch it afterwards or not?
- **P5–P7 are proofs about cryptographic games.** A base for them in our own language exists: "VCVio is a Lean library for machine-checked proofs about cryptographic games, primitives, protocols, and implementations" [9]. A finished proof of a private retrieval scheme or of RFC 9497 in Lean: not found (looked at in that library's own description alone). For P7 the standard itself names the assumption for one key and evaluations one at a time. Several keys or a batch need an argument of their own.
- **Nothing has to be proved about the service, its store or its logs.** What never arrives cannot be stored. This is the reason to put the claims at the caller.

The claims are replayed as all others are: `fva trust` on the domain, every kernel of the profile, on the caller's machine if he wants.

## 6. What it costs

**M1.** A summary of one entry with one target takes about 0.8 KB as JSON, with the code record of three functions about 1.6 KB (computed on made-up entries within the bounds of `docs/api.md`; an entry with 256 targets takes about 50 KB). The table is an illustration with today's summaries of one target. A whole copy is larger: it also has the older revisions and the names of the bundles.

| Entries | Catalog, plain | Catalog with code records |
|---|---|---|
| 1,000 | 0.8 MB | 1.6 MB |
| 100,000 | 78 MB | 158 MB |
| 1,000,000 | 783 MB | 1.6 GB |

The first sync reads all of it, later ones only what changed, once there is a feed of changes behind `catalog_revision`. A million entries are 6 to 13 seconds of transfer at 1 Gbit a second, in a thousand pages or more. We expect this to be affordable for a small library, and check 6 in § 9 measures it. Then a private form of the lookup itself is not needed. Whether it stays affordable at a million entries is not shown: the time to build the copy, its memory and slow connections have not been measured.

**M3.** Our five first archives have 16 to 420 KB. The exports beside them are the large part, up to 195 MB, in pieces of 4 MiB. Speeds of private retrieval as the authors of each scheme report them, in their own units. Each request makes the server read the whole library, and the speed says how much of it one core reads in a second:

| Scheme | Records | Speed on one core | Traffic, what the caller keeps |
|---|---|---|---|
| SimplePIR [1] | 1 GB of single bits | 10 GB a second | 242 KB; a hint of 121 MB |
| YPIR [10] | 32 GB, one byte asked for | 12.1 GB a second | 2.5 MB; none |
| Spiral, for streams [12] | 16,384 records of 1 MB | 1.35 GB a second | a query of 8 MB, parameters of 88 MB; the answer is 1.3 times the record |
| Respire [11] | 1,048,576 records of 256 bytes | 0.2 GB a second | 6.1 KB; 3.9 MB |

So records of a megabyte have been measured. What follows are two illustrations, no measurements. A library of 1,000 results with 10 MB of exports each has 10 GB. If Spiral kept its speed on it, one record of 1 MB would take about 7 seconds of one core (10 / 1.35), and an export needs many records. In SimplePIR's layout with one record in a column, 1,000 records of 4 MiB make a library of 4.2 GB. At 9 bits an element a column has 3,728,271 rows, and the hint has 1,024 numbers of 4 bytes for each row: 15.3 GB. This layout is unattractive for a first download.

We found no measurement of a whole result delivered out of a library like ours. This has to be measured, against the plain way of a mirror that a second firm runs, before P6 is worth a proof.

## 7. What stays trusted

- The caller's machine: the processor, the operating system, Lean's compiler and runtime, his source of random numbers (P5 and later).
- For P2 and P3: the program that talks to the network (curl and its TLS library). The claims say what it is given. They do not say that it adds nothing. The offline commands do not start it.
- That the caller runs this client. A caller who writes his own can send what he likes.
- The kernels that accept the proofs, and that the reviewed definitions (`released`, the public part, `view`) say what a reader thinks they say.

## 8. What this never covers

- That a caller asks, at what time, how often, under which account. A script that syncs at each build shows when he builds. M5 hides who, not when.
- The choice and the size of what he fetches, until M3. A fetch after a new entry came out can point to one question.
- What he releases, and what follows from it together with what is public.
- What he publishes later, or tells by an error report.
- Other programs on his machine: the arguments of a child process and the client's cache are readable there. The cache holds what he fetched.
- An operator who holds an entry back, or answers one caller late. P4 shows a different catalog, no silence.

## 9. First step, and what would reject it

The first step is M1, M2, the whole set at once (M3) and the claims P1–P4. After it, this would be true: **"In offline lookup and check, this client sends no lookup keys and no checker input. Sync and downloads show your account, the time, sizes and the objects that you take, and those can identify your question. Online lookups send the lookup keys, online checks send the checker's input, and proof requests send the fields that you submit."**

Checks, written before the code. Each claim gets a planted leak that must break its proof and turn its check red.

1. **No network.** Offline commands run in a namespace without a network and under a tracer, with the build, the helper and every other process that they start: no socket, no curl. Planted: a build that asks the service when the copy is a day old.
2. **Two questions, one view.** Pairs of whole histories run against a recorded service. Both of a pair start with the same public part and release the same up to each point. They differ in the question: hit and miss, keys and inputs of different lengths. There are pairs with a cold cache, with a warm one, with errors, with a restart in the middle. Everything that the client gives to the network program is compared: method, address, headers, body, order, number. No pair is left out because its sizes differ. One different byte rejects the step. Planted: a page size that depends on the first byte of the last question; one more repeat after a miss; an export that is taken only if the statement matched.
3. **No early word.** A request that the caller stops before he consents leaves nothing at the service. In a request that goes through, nothing that he releases goes out before he has consented. Planted: a client that sends first.
4. **A special catalog.** The checkpoint comes from elsewhere. Another catalog, an older one that has a valid hash of its own, and one that changed between two pages are refused before the old copy is replaced and before anything is fetched. Planted: a client without the comparison.
5. **A marked question.** A question with a value that occurs nowhere else is asked with the offline command while the live service runs. The value and its hash are searched, each on its own, in the store's files, the journal and the proxy's log: 0 finds there, 1 at the caller. The same search finds a marked online lookup. This is a spot check, no proof.
6. **Speed.** First sync, later syncs and lookups are measured on the library of that time, and on made-up ones of 10,000 and 100,000 entries, in repeated pairs with the online way. This check describes. It has no limit that decides.

The step is rejected, and the claims are not weakened, if one of P1 to P4 can only be stated about a part of the shipped client. The parts that § 7 names as trusted are the exception.

**What the founder decides first:**

1. Whether callers get this at all, and which. The rule today is that requests feed the library and that paid zero retention is the only way out (`Decisions` → Request data). An offline lookup is a way out for everyone, and technically it is open already. It also means that every caller holds a copy of the catalog's descriptions.
2. Whether the library takes finished proofs from callers, and under which terms (M4).
3. Whether a delivery may be blind at all: one price and one set of terms for each group, no refusal by entry (M3).
4. Whether a second firm may take part, as a mirror or as a relay (M3–M5).
5. Whether rented hardware changes the answer for the compute endpoints (M6).

Order of work after that: M1 with M2, P1–P4 → if hiding the delivery matters to somebody: the measurement of M3 against a mirror → P5 and P7 with the blind key → P6 last.

## Sources

Read on 2026-12-31, quotes verbatim. An independent scientist appraised this document twice before publication. His findings are worked in; the changes that follow from his second look have had no other reader.

1. A. Henzinger et al., "One Server for the Price of Two: Simple and Fast Single-Server Private Information Retrieval", USENIX Security 2023, § 4.3, and the repository's README (`https://github.com/ahenzinger/simplepir`): "SimplePIR has a throughput of roughly 10 GB/s/core, 121 MB of offline download, and 242 KB of online communication", one thread on AWS `c5n.metal`.
2. RFC 9497, "Oblivious Pseudorandom Functions (OPRFs) Using Prime-Order Groups", abstract; § 7.1: "The server does not learn anything about the client input x, even with unbounded computation"; § 7.2.1 for the assumption behind P7.
3. A. Davidson et al., "STAR: Secret Sharing for Private Threshold Aggregation Reporting", arXiv 2109.10074v5, § 4.4.
4. `draft-ietf-ppm-dap-21`, abstract.
5. RFC 9458, "Oblivious HTTP", abstract; § 6 for who may run the relay.
6. RFC 9576, "The Privacy Pass Architecture".
7. AMD-SB-3040, 2025-10-28, `https://www.amd.com/en/resources/product-security/bulletin/amd-sb-3040.html`.
8. `https://tee.fail/`, questions and answers.
9. `https://github.com/Verified-zkEVM/VCV-io`, README.
10. S. J. Menon, D. J. Wu, "YPIR", IACR ePrint 2024/270, abstract.
11. A. Burton, S. J. Menon, D. J. Wu, "Respire", IACR ePrint 2024/1165, abstract and § 4.2, Table 1.
12. S. J. Menon, D. J. Wu, "Spiral: Fast, High-Rate Single-Server PIR via FHE Composition", IEEE S&P 2022, Table 5 (streaming variant, AWS `c5n.2xlarge`, one thread).
