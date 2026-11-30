/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Piltz.Main
import Piltz.MainSharp
import Piltz.SharpImpEps

/-!
# The Piltz divisor problem under the Riemann hypothesis: root file

The headline theorems are in `Piltz/Main.lean` and `Piltz/MainSharp.lean`; their statements over Mathlib only
are in `Piltz/Statement.lean`. The commands below print, during `lake build`, the axioms each of them depends
on. The first eight use the axiom `riemannHypothesis` of `Piltz/Upstream.lean`; the others take RH or the
Lindelöf hypothesis as an explicit hypothesis, or are unconditional, and use Lean's three standard axioms only.
-/

#print axioms piltz_divisor_problem
#print axioms piltz_divisor_problem_statement
#print axioms piltz_divisor_problem_poly
#print axioms dirichlet_divisor_problem_half
#print axioms piltz_mainTerm_unique
#print axioms piltz_divisor_problem_sharp
#print axioms piltz_divisor_problem_sharp_statement
#print axioms littlewood_bound
#print axioms Piltz.lindelof_iff_piltz
#print axioms Piltz.lindelofIffPiltz
#print axioms Piltz.piltz_of_lindelof
#print axioms Piltz.piltz_of_riemannHypothesis
#print axioms Piltz.piltz_sharp_of_riemannHypothesis
#print axioms Piltz.littlewoodOfRH
#print axioms Piltz.lindelofOfRH
#print axioms PiltzStatement.sharp_imp_eps
