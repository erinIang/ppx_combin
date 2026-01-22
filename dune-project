(lang dune 3.0)
(name ppx_combin)
(generate_opam_files true)

(license ISC)
(authors "laith")
(maintainers "laith")
(source (github erinIang/ppx_combin))

(package
 (name ppx_combin)
 (synopsis "Parser combinator ppx compiling to recursive descent")
 (depends
  (ocaml (>= 4.14))
  (ppxlib (>= 0.28.0))))
