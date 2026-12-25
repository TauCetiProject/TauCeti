/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.RingTheory.Almost.Projective.Basic
public import TauCeti.RingTheory.Almost.Pure.Basic
import TauCeti.RingTheory.Almost.Finiteness.Nakayama
import TauCeti.RingTheory.Almost.Finiteness.Presentation
import TauCeti.RingTheory.Almost.Projective.Presentation

/-!
# Almost isomorphisms modulo a tight ideal

Let `(R, m)` be a basic setup and `J` an ideal with `m * J` contained in the Jacobson radical of
`R` and `m * J ^ n ≤ m₀` for some `n` and some finitely generated ideal `m₀ ≤ m`. This file proves
that a linear map `f : N → M` from an almost finitely generated module to an almost finite
projective module is an almost isomorphism as soon as it is one after tensoring with `R ⧸ J`. This
is how almost isomorphisms of almost finite projective modules are detected modulo a tight ideal.

## Main results

* `TauCeti.Almost.BasicSetup.IsAlmostFiniteProjective.isAlmostPure_subtype_ker`: the kernel of a
  surjective linear map onto an almost finite projective module is an almost pure submodule.
* `TauCeti.Almost.BasicSetup.IsAlmostFiniteProjective.isAlmostIso_lTensor_quotient_iff`: under the
  hypotheses above, `(R ⧸ J) ⊗ f` is an almost isomorphism iff `f` is.

## References

* O. Gabber and L. Ramero, *Almost Ring Theory*, Lemma 5.1.6 and Corollary 5.1.7.
-/

public section

open LinearMap Submodule TensorProduct

namespace TauCeti.Almost.BasicSetup

variable {R : Type*} [CommRing R] {S : BasicSetup R} {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The kernel of a surjective linear map onto an almost finite projective module is an almost pure
submodule. -/
theorem IsAlmostFiniteProjective.isAlmostPure_subtype_ker (hM : S.IsAlmostFiniteProjective M)
    {f : N →ₗ[R] M} (hf : Function.Surjective f) : S.IsAlmostPure (ker f).subtype := by
  refine isAlmostPure_of_forall_exists_comp_eq_smul_id fun ε hε ↦ ?_
  obtain ⟨r, u, v, huv⟩ := isAlmostFiniteProjective_iff.mp hM ε hε
  obtain ⟨t, ht⟩ := Module.projective_lifting_property f v hf
  have hfs (x : N) : f (t (u (f x))) = ε • f x := by
    rw [← LinearMap.comp_apply f t, ht, ← LinearMap.comp_apply v u, huv]
    simp
  -- `t ∘ u` is a section of `f` up to `ε`, so `ε • id - t ∘ u ∘ f` takes values in `ker f`.
  exact ⟨(ε • LinearMap.id - t ∘ₗ u ∘ₗ f).codRestrict (ker f) fun x ↦ by simp [hfs],
    by ext; simp⟩

/-- Let `f : N → M` be a linear map whose kernel is an almost pure submodule. If the kernel of
`P ⊗ f` is almost zero, then so is `P ⊗ ker f`. -/
private theorem isAlmostZero_tensorProduct_ker {f : N →ₗ[R] M}
    (hf : S.IsAlmostPure (ker f).subtype) {P : Type*} [AddCommGroup P] [Module R P]
    (h : S.IsAlmostZero (ker (f.lTensor P))) : S.IsAlmostZero (P ⊗[R] ker f) := by
  refine isAlmostZero_iff.mpr fun ε hε x ↦ S.mul_induction_on hε (fun a ha b hb ↦ ?_)
    fun a b ha hb ↦ by rw [add_smul, ha, hb, add_zero]
  have hx : (ker f).subtype.lTensor P x ∈ ker (f.lTensor P) := by
    rw [LinearMap.mem_ker, ← LinearMap.lTensor_comp_apply, f.comp_ker_subtype, lTensor_zero,
      LinearMap.zero_apply]
  have hbx : b • x ∈ ker ((ker f).subtype.lTensor P) := by
    simpa using congr_arg Subtype.val (h.smul_eq_zero hb ⟨_, hx⟩)
  simpa [mul_smul] using congr_arg Subtype.val
    ((hf.isAlmostZero_ker_lTensor P).smul_eq_zero ha ⟨_, hbx⟩)

/-- **Almost isomorphisms are detected modulo a tight ideal**. Let `(R, m)` be a basic setup and `J`
an ideal such that `m * J` lies in the Jacobson radical of `R` and `m * J ^ n` lies in a finitely
generated ideal `m₀ ≤ m`. Let `f : N → M` be a linear map from an almost finitely generated module
to an almost finite projective module. Then `(R ⧸ J) ⊗ f` is an almost isomorphism if and only if
`f` is an almost isomorphism. -/
theorem IsAlmostFiniteProjective.isAlmostIso_lTensor_quotient_iff
    (hM : S.IsAlmostFiniteProjective M) (hN : S.AlmostFG N) {J m₀ : Ideal R} {n : ℕ}
    (hJ : S.ideal * J ≤ Ring.jacobson R) (hm : m₀ ≤ S.ideal) (hfg : m₀.FG)
    (hn : S.ideal * J ^ n ≤ m₀) {f : N →ₗ[R] M} :
    S.IsAlmostIso (f.lTensor (R ⧸ J)) ↔ S.IsAlmostIso f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.lTensor _⟩
  obtain ⟨hker, hcoker⟩ := isAlmostIso_iff.mp h
  have hCfg : S.AlmostFG (M ⧸ range f) :=
    hM.almostFG.of_isAlmostZero_quotient_range (f := (range f).mkQ) <| by
      rw [range_mkQ]
      exact S.isAlmostZero_of_subsingleton
  have hCJ : S.IsAlmostZero ((R ⧸ J) ⊗[R] (M ⧸ range f)) :=
    ((lTensor.equiv (R ⧸ J) (exact_map_mkQ_range f) (mkQ_surjective _)).isAlmostZero_iff S).mp
      hcoker
  have hC : S.IsAlmostZero (M ⧸ range f) := hCfg.isAlmostZero_of_quotient_smul_top hJ hm hfg hn
    (((quotTensorEquivQuotSMul _ J).isAlmostZero_iff S).mp hCJ)
  -- The range of `f` is almost isomorphic to `M`, so it is almost finite projective too.
  have hincl : S.IsAlmostIso (range f).subtype := by
    rw [isAlmostIso_iff, ker_subtype, range_subtype]
    exact ⟨S.isAlmostZero_of_subsingleton, hC⟩
  have hrange := hincl.isAlmostFiniteProjective_iff.mpr hM
  have hK := hrange.almostFP.almostFG_ker hN f.rangeRestrict f.surjective_rangeRestrict
  have hpure := hrange.isAlmostPure_subtype_ker f.surjective_rangeRestrict
  rw [ker_rangeRestrict] at hK hpure
  exact isAlmostIso_iff.mpr ⟨hK.isAlmostZero_of_quotient_smul_top hJ hm hfg hn
    (((quotTensorEquivQuotSMul _ J).isAlmostZero_iff S).mp
      (isAlmostZero_tensorProduct_ker hpure hker)), hC⟩

end TauCeti.Almost.BasicSetup
