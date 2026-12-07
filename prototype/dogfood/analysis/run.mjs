// PROTOTYPE (disposable): the analysis a user runs. CPM of data/counts.tsv by edgeR::cpm inside webR.
// --edger pinned (default) = edgeR 4.99.10's webR build from fva-artifacts (the binary fva proved);
// --edger current = whatever bioc.r-universe.dev serves today (a new user's install).
// Writes results/cpm.tsv, results/edgeR.so (the module the run loaded), results/wrapper-check.txt.
import { WebR } from 'webr';
import { readFile, writeFile, mkdir } from 'node:fs/promises';
import { createHash } from 'node:crypto';

const mode = process.argv.includes('--edger') ? process.argv[process.argv.indexOf('--edger') + 1] : 'pinned';
if (!['pinned', 'current'].includes(mode)) { console.error('usage: node run.mjs [--edger pinned|current]'); process.exit(2); }
const out = mode === 'pinned' ? 'results' : 'results-current';
const sha = (b) => createHash('sha256').update(b).digest('hex');

const webR = new WebR();
await webR.init();
await webR.FS.mkdir('/data');
await webR.FS.writeFile('/data/counts.tsv', await readFile('data/counts.tsv'));
// locfit has no WebAssembly build anywhere; edgeR imports it ⇒ a stub that stops when called (cpm never calls it).
for (const p of ['/stub', '/stub/locfit', '/stub/locfit/R', '/stublib']) await webR.FS.mkdir(p);
for (const f of ['DESCRIPTION', 'NAMESPACE', 'R/locfit.R']) await webR.FS.writeFile('/stub/locfit/' + f, await readFile('stub/locfit/' + f));
await webR.evalRVoid(await readFile('stub/install-stub.R', 'utf8'));
await webR.evalRVoid('stub_install("/stub/locfit", "/stublib"); .libPaths(c("/stublib", .libPaths()))');
await webR.evalRVoid('webr::install("statmod", quiet = TRUE); webr::install("limma", repos = "https://bioc.r-universe.dev", quiet = TRUE)');
console.log('analysis: locfit = STUB (no WebAssembly build exists; edgeR imports it, cpm() never calls it)');
if (mode === 'pinned') {
  const tgz = await readFile('.cache/edgeR_4.99.10.tgz');
  await webR.FS.mkdir('/pinned');
  await webR.FS.writeFile('/pinned/edgeR.tgz', tgz);
  await webR.evalRVoid('untar("/pinned/edgeR.tgz", exdir = "/pinned/lib", tar = "internal"); .libPaths(c("/pinned/lib", .libPaths()))');
} else {
  await webR.evalRVoid('webr::install("edgeR", repos = "https://bioc.r-universe.dev", quiet = TRUE)');
}
const res = await webR.evalRString(`
  suppressMessages(library(edgeR))
  x <- as.matrix(read.delim("/data/counts.tsv", row.names = 1, check.names = FALSE))
  storage.mode(x) <- "double"
  lib <- colSums(x)
  y <- cpm(x, lib.size = lib)
  # %.17g round-trips every binary64 value (write.table alone prints 15 digits)
  out <- matrix(sprintf("%.17g", y), nrow(y), dimnames = dimnames(y))
  write.table(out, "/data/cpm.tsv", sep = "\\t", quote = FALSE, col.names = NA)
  ref <- sweep(x * 1e6, 2, lib, "/")
  same <- identical(unname(y), unname(ref))
  back <- as.matrix(read.delim("/data/cpm.tsv", row.names = 1, check.names = FALSE))
  readback <- identical(unname(back), unname(y))
  writeLines(c(paste("edgeR", as.character(packageVersion("edgeR"))),
               paste("R", R.version.string),
               paste("cpm equals count*1e6/lib.size bit for bit:", same),
               paste("cpm.tsv reads back bit for bit:", readback),
               paste("cells:", length(y))), "/data/wrapper-check.txt")
  so <- system.file("libs", "edgeR.so", package = "edgeR")
  file.copy(so, "/data/edgeR.so", overwrite = TRUE)
  paste(as.character(packageVersion("edgeR")), so, same && readback, sep = "|")
`);
await mkdir(out, { recursive: true });
for (const f of ['cpm.tsv', 'wrapper-check.txt', 'edgeR.so']) await writeFile(`${out}/${f}`, await webR.FS.readFile('/data/' + f));
const so = await readFile(`${out}/edgeR.so`);
const [ver, path, same] = res.split('|');
console.log(`analysis: edgeR ${ver} (${mode}) loaded ${path}`);
console.log(`analysis: edgeR.so sha256 ${sha(so)} (${so.length} bytes) → ${out}/edgeR.so`);
console.log(`analysis: cpm bit-identical to count*1e6/lib.size + table reads back exactly: ${same} → ${out}/cpm.tsv`);
webR.close();
process.exit(same === 'TRUE' ? 0 : 1);
