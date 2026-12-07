# PROTOTYPE: installs the locfit stub by hand (webR cannot run R CMD INSTALL: no system()).
stub_install <- function(src, lib) {
  dst <- file.path(lib, "locfit"); dir.create(file.path(dst, "Meta"), recursive = TRUE); dir.create(file.path(dst, "R"))
  desc <- tools:::.read_description(file.path(src, "DESCRIPTION"))
  desc["Built"] <- paste0("R ", getRversion(), "; ; ", format(Sys.time(), tz = "UTC"), "; unix")
  write.dcf(t(desc), file.path(dst, "DESCRIPTION"))
  file.copy(file.path(src, "NAMESPACE"), dst)
  saveRDS(tools:::.split_description(desc), file.path(dst, "Meta", "package.rds"))
  saveRDS(parseNamespaceFile("locfit", lib), file.path(dst, "Meta", "nsInfo.rds"))
  file.copy(file.path(src, "R", "locfit.R"), file.path(dst, "R", "locfit"))
}
