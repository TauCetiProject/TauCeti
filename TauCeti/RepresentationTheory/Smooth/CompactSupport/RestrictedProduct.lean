/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactSupport
public import TauCeti.Topology.LocallyConstant.CompactSupport.RestrictedProduct

/-!
# Translation of factorizable test functions on a restricted product

Let `U i` be compact open subgroups of Hausdorff topological groups `G i`. A restricted pure tensor
`⨂ₜ i, f i` of test functions on the factors, with `f i = 1_{U i}` for almost all `i`, gives the
test function `x ↦ ∏ᶠ i, f i (x i)` on `Πʳ i, [G i, U i]`. Its left translate by `x` is the test
function of the translates of the `f i` by the coordinates `x i`.

## Main results

* `LocallyConstant.compactlySupported.compactlySupportedRep_restrictedTensorHom_tprod`: translation
  of a factorizable function is translation of its factors.
-/

public section

open Filter TauCeti
open scoped RestrictedProduct

namespace LocallyConstant.compactlySupported

variable {ι : Type*} [DecidableEq ι] {A : Type*} [CommSemiring A] {G : ι → Type*}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, T2Space (G i)]
  [∀ i, IsTopologicalGroup (G i)] {U : ∀ i, OpenSubgroup (G i)}
  (hU : ∀ i, IsCompact (U i : Set (G i)))

/-- **Translation of a factorizable test function is translation of its factors.** -/
theorem compactlySupportedRep_restrictedTensorHom_tprod (x : Πʳ i, [G i, U i])
    (f : ∀ i, compactlySupported A (G i) A)
    (hf : {i | f i ≠ ⟨compactOpenIndicator ((U i).toCompactOpens (hU i)) 1,
      compactOpenIndicator_mem_compactlySupported _ 1⟩}.Finite) :
    compactlySupportedRep A _ _ A x
        (restrictedTensorHom A (fun i ↦ (U i).coe_toCompactOpens (hU i))
          (RestrictedTensor.tprod A _ f hf)) =
      restrictedTensorHom A (fun i ↦ (U i).coe_toCompactOpens (hU i))
        (RestrictedTensor.tprod A _ (fun i ↦ compactlySupportedRep A (G i) (G i) A (x i) (f i))
          (eventually_cofinite.1 (((eventually_cofinite.2 hf).and x.eventually).mono fun i h ↦ by
            rw [h.1, compactlySupportedRep_apply_compactOpenIndicator,
              OpenSubgroup.smul_toCompactOpens (hU i) h.2]))) := by
  ext y
  simp [compactlySupportedRep_apply_coe]

end LocallyConstant.compactlySupported
