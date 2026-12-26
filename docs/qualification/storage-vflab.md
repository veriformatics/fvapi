# Storage on vflab: what the store has run on (agent-read; `docs/contracts/U4-store.md` P5, `U4B-native.md` § 5)

Tier: data. A record of two real stacks + of what ran on them, never a claim about power loss: that needs disposable disks (U15). A change of kernel, OpenZFS, mount or pool property below = the runs again before the store serves from it.

| | ZFS (the store's home) | ext4 |
|---|---|---|
| where | dataset `data` at `/srv/data`, pool = one mirror of two NVMe SSDs | `/`, a logical volume on one SATA SSD |
| software | OpenZFS + kernel module 2.4.1-1ubuntu5.1 | the kernel's |
| kernel | 7.0.0-48-generic (Ubuntu 26.04.1) | the same |
| mount | rw, noatime, xattr=sa, posixacl, casesensitive | rw, relatime; ordered data (default) |
| on-disk | sync=standard, logbias=latency, recordsize=128K, compression=zstd, encryption=aes-256-gcm, checksum=on, copies=1, ashift=12, autotrim=on, dnodesize=auto | 4 KiB blocks, journal + metadata checksums, no casefold |
| names | normalization=formD, utf8only=on: the store's names are ASCII, unchanged by either | bytes |
| on a device error | failmode=wait: calls hang, no errno comes back ⇒ the service's watchdog (U7), not the store, must notice | errors=continue: the call that failed answers its errno; the file system stays mounted |
| drive cache | volatile write-back, FUA | volatile write-back, no FUA (flush commands alone) |

| what ran | tmpfs | ext4 | ZFS |
|---|---|---|---|
| shared blind suite, native backend (5,335 cases) | pass | pass | pass |
| blind native suite `TestsU4N` (516 cases, both namespace profiles: rename without replacing, link + unlink) | pass; at 496 cases also with a fault at every place (`--all`) | pass | pass |
| process memory per small request (≈ 2,574 B stored), requests 7,681–10,240 | 8,668 B | not measured | 11,184 B |
| commit latency, one caller → 64 callers | p50 64, p99 156 ms → p50 213, p99 328 ms | not measured | p50 134, p99 232 ms → p50 1,776, p99 2,819 ms |

Open, each with its owner: loss of power on this stack (U15, disposable pools); a drive that lies about its flush (not testable here, named residual); a full disk + a quota (U15); the store's own dataset (U15).
