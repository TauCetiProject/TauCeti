/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CategoryTheory.Cutoff
public import TauCeti.Topology.CategoryTheory.Groupoid.Effective.Topology

/-!
# Cutoff functions of the effective quotient

Let `C` be a topological groupoid whose source is a local homeomorphism, with ineffective kernels
`K_x` (`TauCeti.ineffectiveKernel`) and effective quotient `C_eff`
(`TauCeti.EffectiveQuotient C`), whose objects are those of `C`. The projection `C ⥤ C_eff`
identifies two arrows exactly when they induce the same germ, and the arrows `x ⟶ y` inducing a
given germ form a coset of `K_x` (`TauCeti.natCard_hom_eq_natCard_ineffectiveKernel_mul`). So a
sum over the arrows of `C` out of `x` becomes a sum over the arrows of `C_eff` out of `x`, each
weighted by the order of the kernel:

`∑ᶠ b ∈ s_eff⁻¹(x), |K_(t b)| g(t b) = ∑ᶠ a ∈ s⁻¹(x), g(t a)`

(`TauCeti.finsum_mem_preimage_left_singleton_toEffectiveQuotient_obj`), the order of the kernel
being constant along arrows (`TauCeti.card_ineffectiveKernel_eq_of_iso`).

This compares the cutoff functions (`TauCeti.Quiver.IsCutoff`) of the two groupoids. If `c` is a
cutoff function of `C`, then `x ↦ |K_x| c(x)` is one of `C_eff`
(`TauCeti.Quiver.IsCutoff.effectiveQuotient`); conversely, if `d` is a cutoff function of
`C_eff` and the source-target map of `C` is proper, so that every kernel is finite, then
`x ↦ d(x) / |K_x|` is one of `C`
(`TauCeti.Quiver.IsCutoff.of_effectiveQuotient`). Cutoff functions weight a point by the inverse
order of its isotropy group, so passing to the effective quotient multiplies these weights by the
order of the ineffective kernel, which the effective quotient no longer sees.

## Main results

* `TauCeti.finsum_mem_preimage_left_singleton_toEffectiveQuotient_obj`: sums over the arrows out
  of `x` in `C` and in `C_eff`.
* `TauCeti.Quiver.IsCutoff.effectiveQuotient`, `TauCeti.Quiver.IsCutoff.of_effectiveQuotient`:
  cutoff functions of `C` and of `C_eff` determine each other.

## References

* A. Weinstein, *The volume of a differentiable stack*, Lett. Math. Phys. 90 (2009), 353–371
  (cutoff functions on proper étale groupoids).
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in
  Mathematics 171, Cambridge University Press, 2007, Chapter 1 (ineffective orbifolds and their
  effective reductions).
-/

public section

open CategoryTheory Function Set Topology

namespace TauCeti

variable {C : Type*} [Groupoid C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]

/-- If only finitely many arrows out of `x` have their target in the support of `g`, the same
holds for the arrows of the effective quotient out of `x`: each of them lifts to an arrow of the
groupoid with the same endpoints. -/
private theorem finite_preimage_left_singleton_toEffectiveQuotient_obj {M : Type*} [Zero M]
    {g : C → M} {x : C}
    (hg : (Quiver.Total.left ⁻¹' {x} ∩ Quiver.Total.right ⁻¹' support g).Finite) :
    (Quiver.Total.left ⁻¹' {(toEffectiveQuotient C).obj x} ∩
      Quiver.Total.right ⁻¹' support fun y ↦ g ((EffectiveQuotient.objEquiv C).symm y)).Finite := by
  refine (hg.image (toEffectiveQuotient C).toPrefunctor.mapTotal).subset fun b ⟨hbx, hgb⟩ ↦ ?_
  obtain ⟨a, rfl⟩ := EffectiveQuotient.mapTotal_surjective b
  simp only [mem_preimage, mem_singleton_iff, Prefunctor.mapTotal_left,
    Functor.toPrefunctor_obj] at hbx
  simp only [mem_preimage, mem_support, Prefunctor.mapTotal_right, Functor.toPrefunctor_obj,
    EffectiveQuotient.objEquiv_symm_toEffectiveQuotient_obj] at hgb
  exact ⟨a, ⟨(isHomeomorph_toEffectiveQuotient_obj (C := C)).injective hbx, hgb⟩, rfl⟩

variable [IsTopologicalGroupoid C] (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C))

include hs in
/-- **Sums over the arrows of the effective quotient.** In an étale groupoid, summing a function of
the target over the arrows out of `x` is the same as summing it, weighted by the order of the
ineffective kernel at the target, over the arrows of the effective quotient out of `x`: the arrows
of the groupoid inducing a given germ form a coset of the kernel. Only finitely many arrows out of
`x` may have their target in the support of the function. -/
theorem finsum_mem_preimage_left_singleton_toEffectiveQuotient_obj (g : C → ℝ) (x : C)
    (hg : (Quiver.Total.left ⁻¹' {x} ∩ Quiver.Total.right ⁻¹' support g).Finite) :
    ∑ᶠ b ∈ Quiver.Total.left ⁻¹' {(toEffectiveQuotient C).obj x},
        (Nat.card (ineffectiveKernel hs ((EffectiveQuotient.objEquiv C).symm b.right)) : ℝ) *
          g ((EffectiveQuotient.objEquiv C).symm b.right) =
      ∑ᶠ a ∈ Quiver.Total.left ⁻¹' {x}, g a.right := by
  set F := toEffectiveQuotient C
  set e := EffectiveQuotient.objEquiv C
  set κ : C → ℝ := fun y ↦ Nat.card (ineffectiveKernel hs y)
  -- The order of the kernel is constant along the arrows out of `x`.
  have hκ (b : Quiver.Total (EffectiveQuotient C)) (hb : b ∈ Quiver.Total.left ⁻¹' {F.obj x}) :
      κ (e.symm b.right) * g (e.symm b.right) = κ x * g (e.symm b.right) := by
    obtain ⟨a, rfl⟩ := EffectiveQuotient.mapTotal_surjective b
    simp only [mem_preimage, mem_singleton_iff, Prefunctor.mapTotal_left,
      Functor.toPrefunctor_obj] at hb
    obtain rfl := (isHomeomorph_toEffectiveQuotient_obj (C := C)).injective hb
    simp only [Prefunctor.mapTotal_right, Functor.toPrefunctor_obj, e,
      EffectiveQuotient.objEquiv_symm_toEffectiveQuotient_obj, κ,
      card_ineffectiveKernel_eq_of_iso hs (asIso a.hom)]
  -- Both sums count the targets with the numbers of arrows reaching them.
  have hC := Quiver.Total.finsum_mem_preimage_left_singleton_eq_finsum_natCard_smul g x hg
  have hE := Quiver.Total.finsum_mem_preimage_left_singleton_eq_finsum_natCard_smul
    (fun y ↦ g (e.symm y)) (F.obj x) (finite_preimage_left_singleton_toEffectiveQuotient_obj hg)
  calc ∑ᶠ b ∈ Quiver.Total.left ⁻¹' {F.obj x}, κ (e.symm b.right) * g (e.symm b.right)
      = κ x * ∑ᶠ b ∈ Quiver.Total.left ⁻¹' {F.obj x}, g (e.symm b.right) := by
        rw [finsum_mem_congr rfl hκ, mul_finsum_mem]
    _ = κ x * ∑ᶠ y, Nat.card (F.obj x ⟶ F.obj y) • g y := by
        rw [hE, ← finsum_comp_equiv e]
        simp only [e, F, EffectiveQuotient.objEquiv_apply,
          EffectiveQuotient.objEquiv_symm_toEffectiveQuotient_obj]
    _ = ∑ᶠ a ∈ Quiver.Total.left ⁻¹' {x}, g a.right := by
        rw [hC, mul_finsum]
        refine finsum_congr fun y ↦ ?_
        rw [natCard_hom_eq_natCard_ineffectiveKernel_mul hs x y, nsmul_eq_mul, nsmul_eq_mul,
          Nat.cast_mul, mul_assoc]

namespace Quiver.IsCutoff

include hs in
/-- **Cutoff functions of the effective quotient.** If `c` is a cutoff function of an étale
groupoid, then `x ↦ |K_x| c(x)`, read on the objects of the effective quotient, is a cutoff function
of the effective quotient: its weights are those of `c` multiplied by the orders `|K_x|` of the
ineffective kernels. -/
theorem effectiveQuotient {c : C → ℝ} (hc : IsCutoff c) :
    IsCutoff fun y : EffectiveQuotient C ↦
      (Nat.card (ineffectiveKernel hs ((EffectiveQuotient.objEquiv C).symm y)) : ℝ) *
        c ((EffectiveQuotient.objEquiv C).symm y) := by
  set F := toEffectiveQuotient C
  set e := EffectiveQuotient.objEquiv C
  set c' : EffectiveQuotient C → ℝ := fun y ↦
    (Nat.card (ineffectiveKernel hs (e.symm y)) : ℝ) * c (e.symm y)
  refine ⟨fun y ↦ mul_nonneg (Nat.cast_nonneg _) (hc.nonneg _), fun y ↦ ?_, fun K hK ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    rw [EffectiveQuotient.objEquiv_apply,
      finsum_mem_preimage_left_singleton_toEffectiveQuotient_obj hs c x
        ((hc.finite_preimage_left_singleton_inter hs x).subset
          (inter_subset_inter_right _ (preimage_mono (subset_tsupport c)))),
      hc.finsum_eq_one x]
  · have hFc : Continuous F.obj := isHomeomorph_toEffectiveQuotient_obj.continuous
    have hec : Continuous e.symm :=
      EffectiveQuotient.coe_objHomeomorph_symm (C := C) ▸
        (EffectiveQuotient.objHomeomorph C).symm.continuous
    have hsub : tsupport c' ⊆ e.symm ⁻¹' tsupport c :=
      (tsupport_comp_subset_preimage (fun x ↦ (Nat.card (ineffectiveKernel hs x) : ℝ) * c x)
        hec).trans (preimage_mono (tsupport_mul_subset_right ..))
    -- Every arrow of the effective quotient is the image of an arrow with the same endpoints.
    have himage : Quiver.Total.left ⁻¹' K ∩ Quiver.Total.right ⁻¹' tsupport c' =
        F.toPrefunctor.mapTotal ''
          ((Quiver.Total.left ⁻¹' (e.symm '' K) ∩ Quiver.Total.right ⁻¹' tsupport c) ∩
            Quiver.Total.right ⁻¹' (F.obj ⁻¹' tsupport c')) := by
      ext b
      constructor
      · rintro ⟨hbK, hbc⟩
        obtain ⟨a, rfl⟩ := EffectiveQuotient.mapTotal_surjective b
        simp only [mem_preimage, Prefunctor.mapTotal_left, Prefunctor.mapTotal_right,
          Functor.toPrefunctor_obj] at hbK hbc
        refine ⟨a, ⟨⟨⟨F.obj a.left, hbK, ?_⟩, ?_⟩, hbc⟩, rfl⟩
        · exact EffectiveQuotient.objEquiv_symm_toEffectiveQuotient_obj a.left
        · simpa only [mem_preimage, e, EffectiveQuotient.objEquiv_symm_toEffectiveQuotient_obj]
            using hsub hbc
      · rintro ⟨a, ⟨⟨⟨z, hz, hza⟩, -⟩, ha⟩, rfl⟩
        simp only [mem_inter_iff, mem_preimage, Prefunctor.mapTotal_left,
          Prefunctor.mapTotal_right, Functor.toPrefunctor_obj, ← hza, e, F,
          toEffectiveQuotient_obj_objEquiv_symm]
        exact ⟨hz, ha⟩
    rw [himage]
    exact ((hc.isCompact_preimage_inter (hK.image hec)).inter_right
      ((isClosed_tsupport c').preimage (hFc.comp IsTopologicalGroupoid.continuous_target))
      ).image EffectiveQuotient.isQuotientMap_mapTotal.continuous

include hs in
/-- **Cutoff functions from the effective quotient.** Let `C` be an étale groupoid with Hausdorff
objects and proper source-target map, so that its ineffective kernels `K_x` are finite. If `d` is a
cutoff function of the effective quotient, then `x ↦ d(x) / |K_x|` is a cutoff function of `C`. -/
theorem of_effectiveQuotient [T2Space C]
    (hp : IsProperMap fun a : Quiver.Total C ↦ (a.left, a.right))
    {d : EffectiveQuotient C → ℝ} (hd : IsCutoff d) :
    IsCutoff fun x : C ↦
      d ((toEffectiveQuotient C).obj x) / Nat.card (ineffectiveKernel hs x) := by
  set F := toEffectiveQuotient C
  set c : C → ℝ := fun x ↦ d (F.obj x) / Nat.card (ineffectiveKernel hs x)
  have hκ (x : C) : (Nat.card (ineffectiveKernel hs x) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (natCard_ineffectiveKernel_pos hs hp x).ne'
  have hFc : Continuous F.obj := isHomeomorph_toEffectiveQuotient_obj.continuous
  have hcomp ⦃K : Set C⦄ (hK : IsCompact K) :
      IsCompact (Quiver.Total.left ⁻¹' K ∩ Quiver.Total.right ⁻¹' tsupport c) := by
    have hsub : tsupport c ⊆ F.obj ⁻¹' tsupport d := by
      refine (closure_mono fun x hx ↦ ?_).trans (tsupport_comp_subset_preimage d hFc)
      exact left_ne_zero_of_mul (mem_support.1 hx)
    -- The targets of the arrows of the effective quotient with source over `K` and target in the
    -- support of `d`.
    set L := Quiver.Total.right '' (Quiver.Total.left ⁻¹' (F.obj '' K) ∩
      Quiver.Total.right ⁻¹' tsupport d)
    have hL : IsCompact (F.obj ⁻¹' L) := by
      rw [← EffectiveQuotient.coe_objHomeomorph]
      exact (EffectiveQuotient.objHomeomorph C).isCompact_preimage.2
        ((hd.isCompact_preimage_inter (hK.image hFc)).image EffectiveQuotient.continuous_target)
    refine (hp.isCompact_preimage (hK.prod hL)).of_isClosed_subset
      ((hK.isClosed.preimage IsTopologicalGroupoid.continuous_source).inter
        ((isClosed_tsupport c).preimage IsTopologicalGroupoid.continuous_target))
      fun a ⟨haK, hac⟩ ↦ ⟨haK, ?_⟩
    exact ⟨F.toPrefunctor.mapTotal a, ⟨⟨a.left, haK, rfl⟩, hsub hac⟩, rfl⟩
  refine ⟨fun x ↦ div_nonneg (hd.nonneg _) (Nat.cast_nonneg _), fun x ↦ ?_, hcomp⟩
  rw [← finsum_mem_preimage_left_singleton_toEffectiveQuotient_obj hs c x
    ((TauCeti.Quiver.finite_preimage_left_singleton_inter hs hcomp x).subset
      (inter_subset_inter_right _ (preimage_mono (subset_tsupport c)))),
    ← hd.finsum_eq_one (F.obj x)]
  refine finsum_mem_congr rfl fun b _ ↦ ?_
  simp only [c, F, toEffectiveQuotient_obj_objEquiv_symm, mul_div_cancel₀ _ (hκ _)]

end Quiver.IsCutoff

end TauCeti
