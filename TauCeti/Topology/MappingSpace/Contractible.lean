/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
public import TauCeti.Topology.MappingSpace.Evaluation
import TauCeti.Topology.Homotopy.Contractible
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv

/-!
# Mapping spaces out of a contractible space

For a contractible locally compact space `K` and any space `X`, evaluation `C(K, X) → X` at a point
`v` of `K` is a homotopy equivalence, with inverse the inclusion of the constant maps
(`TauCeti.mappingSpaceEvalHomotopyEquiv`): a homotopy `F` from the identity of `K` to the constant
map at `v` deforms a map `f` through the maps `f ∘ F_t` to the constant map at `f v`. Local
compactness makes this deformation jointly continuous in `f` and `t` for the compact-open topology.

## References

* A. Hatcher, *Algebraic Topology*, Appendix, Proposition A.14 (the exponential law).
-/

public section

namespace TauCeti

variable {K X : Type*} [TopologicalSpace K] [TopologicalSpace X] [LocallyCompactSpace K]
  [ContractibleSpace K]

/-- **Evaluation out of a contractible space.** For a contractible locally compact space `K`,
evaluation `C(K, X) → X` at a point `v` is a homotopy equivalence, with inverse the constant
maps. -/
def mappingSpaceEvalHomotopyEquiv (v : K) : ContinuousMap.HomotopyEquiv C(K, X) X where
  toFun := mappingSpaceEval v
  invFun := ContinuousMap.const'
  left_inv := by
    obtain ⟨F⟩ := ContinuousMap.homotopic_of_contractibleSpace (ContinuousMap.const K v)
      (ContinuousMap.id K)
    exact ⟨{
      toFun x := x.2.comp (F.curry x.1)
      continuous_toFun := continuous_snd.compCM (F.curry.continuous.comp continuous_fst)
      map_zero_left f := ContinuousMap.ext fun k ↦ by simp
      map_one_left f := ContinuousMap.ext fun k ↦ by simp }⟩
  right_inv := by rw [mappingSpaceEval_comp_const']

@[simp]
lemma mappingSpaceEvalHomotopyEquiv_toFun (v : K) :
    (mappingSpaceEvalHomotopyEquiv (X := X) v).toFun = mappingSpaceEval v :=
  (rfl)

@[simp]
lemma mappingSpaceEvalHomotopyEquiv_invFun (v : K) :
    (mappingSpaceEvalHomotopyEquiv (X := X) v).invFun = ContinuousMap.const' :=
  (rfl)

/-- Evaluation `C(K, X) → X` at a point of a contractible locally compact space `K` is a weak
homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_mappingSpaceEval (v : K) :
    (mappingSpaceEval (X := X) v).IsWeakHomotopyEquivalence :=
  (mappingSpaceEvalHomotopyEquiv v).isWeakHomotopyEquivalence

end TauCeti
