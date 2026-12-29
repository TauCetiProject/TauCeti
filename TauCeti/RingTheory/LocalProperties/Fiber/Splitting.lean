/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LocalProperties.Fiber
import TauCeti.RingTheory.Flat.LocalCriterion
import TauCeti.Algebra.Exact.Split
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.LinearAlgebra.TensorProduct.TensorKer

/-!
# Fibrewise splitting into projective modules

A map from a finite module into a projective module splits as an injection if it is injective
over the residue fields of all maximal ideals. Consequently a complex `M → N → P` with `M`
finite, `N` finite projective, and `P` projective which is exact at `M` and `N` on these fibres
admits a contracting homotopy in those two degrees. In particular, it stays exact there after
tensoring with any module, including along nonflat base changes.

The two-degree criterion is the algebraic step in splitting the constants off a perfect model
of the cohomology of the structure sheaf. See the Stacks Project, Tags
[0E62](https://stacks.math.columbia.edu/tag/0E62) and
[0E0L](https://stacks.math.columbia.edu/tag/0E0L).
-/

public section

open scoped TensorProduct

namespace LinearMap

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- For a finite projective target, the cokernel is finitely presented, and flat by the fibrewise
criterion, hence projective, so the injection splits. -/
private theorem exists_leftInverse_of_finite_of_residueField
    [Module.Finite R M] [Module.Finite R N] [Module.Projective R N]
    (f : M →ₗ[R] N)
    (hf : ∀ (I : Ideal R) [I.IsMaximal], Function.Injective (f.lTensor I.ResidueField)) :
    ∃ r : N →ₗ[R] M, r ∘ₗ f = .id := by
  have := f.flat_quotient_range_of_forall_lTensor_residueField_injective hf
  have : Module.FinitePresentation R N := Module.finitePresentation_of_projective R N
  have : Module.FinitePresentation R (N ⧸ range f) :=
    Module.finitePresentation_of_surjective (range f).mkQ (Submodule.mkQ_surjective _) (by
      simpa only [Submodule.ker_mkQ, ← range_eq_map] using
        (Module.Finite.fg_top (R := R) (M := M)).map f)
  have : Module.Projective R (N ⧸ range f) := Module.Flat.projective_of_finitePresentation
  exact ((f.exact_map_mkQ_range.split_tfae (f.injective_of_forall_lTensor_residueField_injective hf)
    (Submodule.mkQ_surjective _)).out 1 2).mp
    (Module.projective_lifting_property (range f).mkQ LinearMap.id (Submodule.mkQ_surjective _))

/-- A map from a finite module into a projective module has a left inverse if and only if
it is injective on the residue-field fibres at all maximal ideals. -/
theorem exists_leftInverse_iff_forall_injective_lTensor_residueField
    [Module.Finite R M] [Module.Projective R N] (f : M →ₗ[R] N) :
    (∃ r : N →ₗ[R] M, r ∘ₗ f = .id) ↔
      ∀ (I : Ideal R) [I.IsMaximal], Function.Injective (f.lTensor I.ResidueField) := by
  refine ⟨fun ⟨r, hr⟩ I _ ↦ ?_, fun hf ↦ ?_⟩
  · have h : (r.lTensor I.ResidueField) ∘ₗ (f.lTensor I.ResidueField) = .id := by
      rw [← lTensor_comp, hr, lTensor_id]
    exact injective_of_comp_eq_id _ _ h
  -- Factor through a finite free module, on which the fibrewise criterion applies.
  obtain ⟨n, b, a, hab⟩ := f.exists_comp_comp_eq_self_of_projective
  obtain ⟨r, hr⟩ := exists_leftInverse_of_finite_of_residueField (b ∘ₗ f) fun I _ ↦ by
    apply Function.Injective.of_comp (f := a.lTensor I.ResidueField)
    rw [← coe_comp, ← lTensor_comp, ← comp_assoc, hab]
    exact hf I
  exact ⟨r ∘ₗ b, by rw [comp_assoc, hr]⟩

/-- If `M → N → P` is a complex with `M` finite, `N` finite projective and `P` projective, and
its first map is injective and its middle term exact at every maximal residue-field fibre,
it is split exact in those two degrees. -/
theorem exists_leftInverse_and_comp_add_comp_eq_id_of_residueField
    [Module.Finite R M] [Module.Finite R N] [Module.Projective R N]
    [Module.Projective R P] (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (hfg : g ∘ₗ f = 0)
    (hf : ∀ (I : Ideal R) [I.IsMaximal], Function.Injective (f.lTensor I.ResidueField))
    (h : ∀ (I : Ideal R) [I.IsMaximal],
      Function.Exact (f.lTensor I.ResidueField) (g.lTensor I.ResidueField)) :
    ∃ (r : N →ₗ[R] M) (s : P →ₗ[R] N),
      r ∘ₗ f = .id ∧ f ∘ₗ r + s ∘ₗ g = .id := by
  obtain ⟨r, hr⟩ := (f.exists_leftInverse_iff_forall_injective_lTensor_residueField).2 hf
  let q := (range f).mkQ
  let d := (range f).liftQ g (by rw [range_le_ker_iff, hfg])
  have hq : q ∘ₗ f = 0 := range_mkQ_comp f
  have hd : d ∘ₗ q = g := Submodule.liftQ_mkQ _ _ _
  have hex : Function.Exact f q := f.exact_map_mkQ_range
  let e := LinearEquiv.ofBijective (r.prod q)
    (hex.bijective_prod_of_comp_eq_id (Submodule.mkQ_surjective _) hr)
  let i := e.symm.toLinearMap ∘ₗ inr R M (N ⧸ range f)
  have he (x : N) : e x = (r x, q x) := by
    simp [e]
  have hei (x : N ⧸ range f) : e (i x) = (0, x) := e.apply_symm_apply (0, x)
  obtain ⟨s, hs⟩ := (d.exists_leftInverse_iff_forall_injective_lTensor_residueField).2
    fun I _ ↦ (exact_lTensor_iff_injective_lTensor_liftQ I.ResidueField _).mp (h I)
  refine ⟨r, i ∘ₗ s, hr, ?_⟩
  have hsg : (i ∘ₗ s) ∘ₗ g = i ∘ₗ q := by
    rw [← hd]
    exact LinearMap.ext fun x ↦ congrArg i (LinearMap.congr_fun hs (q x))
  rw [hsg]
  refine LinearMap.ext fun x ↦ e.injective ?_
  -- Evaluate the two summands in the product coordinates of the splitting.
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
  rw [map_add, he (f (r x)), hei, he x]
  simpa using And.intro (LinearMap.congr_fun hr (r x)) (LinearMap.congr_fun hq (r x))

end LinearMap
