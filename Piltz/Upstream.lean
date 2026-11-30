/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.

The name and type of the axiom below are those of `theorem riemannHypothesis` in grh/src/Main.lean of
https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207
(Copyright 2026 Anthropic, PBC, Apache License 2.0; the proof there is Levent Alpöge's, with Claude).
Changed here in November 2026: the keyword `theorem` is replaced by `axiom` and the proof is left out.
-/
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# The Riemann hypothesis as an axiom

The only axiom of this project, `riemannHypothesis : RiemannHypothesis`, where `RiemannHypothesis` is Mathlib's
definition (`Mathlib/NumberTheory/LSeries/RiemannZeta.lean`).

Every result of the project that needs RH is first proved with `(hRH : RiemannHypothesis)` as an explicit
hypothesis (`Piltz.piltz_of_riemannHypothesis`, `Piltz.piltz_sharp_of_riemannHypothesis`, `Piltz.lindelofOfRH`,
`Piltz.littlewoodOfRH`), using no axiom beyond Lean's standard three. The axiom is used only to state the same
results without that hypothesis.

Upstream, github.com/lsernau/grh-lean proves

    theorem riemannHypothesis : RiemannHypothesis := New.zeta_zeros_on_line New.grh

with Lean 4.35.0 and Mathlib 56a00585. This project uses Lean 4.36.0 and Mathlib fc4f59e5. Mathlib's definition of
`RiemannHypothesis` is the same text at both revisions, so the statement is the same; but the upstream proof is
not built at this project's revision, and it is not rebuilt or checked here, so the axiom cannot be replaced by an
import of that proof as it stands. Use the theorems with the hypothesis `hRH` to combine this project with any
proof of `RiemannHypothesis`.
-/

axiom riemannHypothesis : RiemannHypothesis
