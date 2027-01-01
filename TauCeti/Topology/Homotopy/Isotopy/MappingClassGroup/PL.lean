/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup
public import TauCeti.Topology.PL.Structure
import TauCeti.Topology.PL.Product

/-!
# The PL mapping class group

Let `s` be a PL structure on a space `M`, a triangulation of `M` by a finite combinatorial
manifold. The self-homeomorphisms of `M` which are piecewise linear in the barycentric coordinates
of `s` (`TauCeti.PLStructure.IsPLMap`) form a subgroup `TauCeti.PLStructure.plHomeomorphSubgroup s`
of `M ≃ₜ M`. Asking for piecewise linearity in one direction suffices, because the inverse of a
piecewise-linear homeomorphism is piecewise linear (`TauCeti.PLStructure.IsPLMap.symm`).

Two of them are **PL isotopic** (`TauCeti.PLStructure.IsPLIsotopic`) when an isotopy through
homeomorphisms joins them whose level-preserving map of `[0, 1] × |K|` is piecewise linear in
barycentric coordinates. PL isotopies reverse, concatenate after rescaling time, and compose on
either side with PL homeomorphisms, so the PL homeomorphisms PL isotopic to the identity form a
normal subgroup `TauCeti.PLStructure.plIsotopicToIdSubgroup s`. The quotient is the **PL mapping
class group** `TauCeti.MappingClassGroupPL s`. A PL isotopy is an isotopy, so the inclusion of
the PL homeomorphisms descends to the forgetful homomorphism
`TauCeti.MappingClassGroupPL.toMappingClassGroupFull s` into the topological mapping class group
`TauCeti.MappingClassGroupFull M`.

For surfaces the forgetful homomorphism is an isomorphism: surjective because every homeomorphism
is isotopic to a PL homeomorphism, injective because isotopic PL homeomorphisms are PL isotopic
(Epstein). Neither statement is proved here.

## Main definitions

* `TauCeti.PLStructure.plHomeomorphSubgroup s`: the PL homeomorphisms of `s`.
* `TauCeti.PLStructure.IsPLIsotopic s f g`: `f` and `g` are joined by a PL isotopy.
* `TauCeti.PLStructure.plIsotopicToIdSubgroup s`: the normal subgroup of PL homeomorphisms PL
  isotopic to the identity.
* `TauCeti.MappingClassGroupPL s`: the PL mapping class group, with its quotient map
  `TauCeti.MappingClassGroupPL.mk s`.
* `TauCeti.MappingClassGroupPL.lift`: a homomorphism out of the PL homeomorphisms trivial on
  those PL isotopic to the identity, descended to the PL mapping class group.
* `TauCeti.MappingClassGroupPL.toMappingClassGroupFull s`: the forgetful homomorphism to
  `TauCeti.MappingClassGroupFull M`.

## Main results

* `TauCeti.PLStructure.IsPLIsotopic.refl`, `TauCeti.PLStructure.IsPLIsotopic.symm`,
  `TauCeti.PLStructure.IsPLIsotopic.trans`: PL isotopy is an equivalence relation on the PL
  homeomorphisms.
* `TauCeti.PLStructure.IsPLIsotopic.mul_left`, `TauCeti.PLStructure.IsPLIsotopic.mul_right`:
  composing with a PL homeomorphism on either side preserves PL isotopy.
* `TauCeti.PLStructure.IsPLIsotopic.isotopic`: a PL isotopy is an isotopy.
* `TauCeti.MappingClassGroupPL.mk_eq_mk_iff`: two PL homeomorphisms have the same PL mapping
  class exactly when they are PL isotopic.
* `TauCeti.MappingClassGroupPL.lift_mk`, `TauCeti.MappingClassGroupPL.hom_ext`,
  `TauCeti.MappingClassGroupPL.eq_lift_iff`: the universal property of the quotient.
* `TauCeti.MappingClassGroupPL.toMappingClassGroupFull_mk`: the forgetful homomorphism sends the
  PL class of `f` to its topological class.
* `TauCeti.MappingClassGroupPL.toMappingClassGroupFull_injective_iff`,
  `TauCeti.MappingClassGroupPL.toMappingClassGroupFull_surjective_iff`: criteria for injectivity
  and surjectivity in terms of isotopies of representatives.

## References

* D. B. A. Epstein, *Curves on 2-manifolds and isotopies*, Acta Math. 115 (1966), 83–107,
  Theorems 6.3 and 6.4 and the Appendix.
* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  Chapters 1 and 4 (PL maps and PL isotopies).
-/

public section

noncomputable section

open Set Function AbstractSimplicialComplex unitInterval

namespace TauCeti

universe u

variable {M : Type u} [TopologicalSpace M] {n : ℕ}

namespace PLStructure

variable (s : PLStructure M n)

/-! ### PL homeomorphisms -/

/-- The **PL homeomorphisms** of a PL structure `s`: the self-homeomorphisms piecewise linear in
the barycentric coordinates of `s`. Their inverses are piecewise linear too
(`TauCeti.PLStructure.IsPLMap.symm`). -/
def plHomeomorphSubgroup : Subgroup (M ≃ₜ M) where
  carrier := {f | s.IsPLMap s f}
  one_mem' := s.isPLMap_id
  mul_mem' hf hg := hf.comp hg
  inv_mem' hf := hf.symm

/-- A homeomorphism is a PL homeomorphism exactly when it is piecewise linear. -/
@[simp]
theorem mem_plHomeomorphSubgroup {f : M ≃ₜ M} : f ∈ s.plHomeomorphSubgroup ↔ s.IsPLMap s f :=
  Iff.rfl

/-! ### PL isotopy -/

/-- Two homeomorphisms are **PL isotopic** for `s` when an isotopy `F` joins them whose slices
are homeomorphisms and whose level-preserving map `(t, y) ↦ (t, F_t y)` of `[0, 1] × |K|` is
piecewise linear in barycentric coordinates: some map `G` piecewise linear on `[0, 1] × |K|` in
coordinates reads `F`. The time coordinate is affine, so only the second component is asked
for. -/
def IsPLIsotopic (f g : M ≃ₜ M) : Prop :=
  ∃ F : Isotopy f.toContinuousMap g.toContinuousMap,
    (∀ t, Surjective fun x => F (t, x)) ∧
      ∃ G : ℝ × (s.ι → ℝ) → (s.ι → ℝ),
        IsPLOn G (Icc 0 1 ×ˢ range fun y : Realization s.K => (y.val : s.ι → ℝ)) ∧
          ∀ (t : I) (y : Realization s.K),
            G ((t : ℝ), (y.val : s.ι → ℝ)) = ((s.e.symm (F (t, s.e y))).val : s.ι → ℝ)

variable {s}

/-- Unfolding `TauCeti.PLStructure.IsPLIsotopic`: an isotopy through homeomorphisms whose
level-preserving map is piecewise linear in barycentric coordinates. -/
theorem isPLIsotopic_iff {f g : M ≃ₜ M} :
    s.IsPLIsotopic f g ↔ ∃ F : Isotopy f.toContinuousMap g.toContinuousMap,
      (∀ t, Surjective fun x => F (t, x)) ∧
        ∃ G : ℝ × (s.ι → ℝ) → (s.ι → ℝ),
          IsPLOn G (Icc 0 1 ×ˢ range fun y : Realization s.K => (y.val : s.ι → ℝ)) ∧
            ∀ (t : I) (y : Realization s.K),
              G ((t : ℝ), (y.val : s.ι → ℝ)) = ((s.e.symm (F (t, s.e y))).val : s.ι → ℝ) :=
  Iff.rfl

namespace IsPLIsotopic

variable {f g h k : M ≃ₜ M}

/-- A PL isotopy is an isotopy. -/
theorem isotopic (hfg : s.IsPLIsotopic f g) : Isotopic f.toContinuousMap g.toContinuousMap :=
  let ⟨F, _⟩ := hfg
  .of_isotopy F

/-- PL isotopy is reflexive on PL homeomorphisms: the constant isotopy. -/
theorem refl (hf : s.IsPLMap s f) : s.IsPLIsotopic f f := by
  obtain ⟨F, hF, hFf⟩ := isPLMap_iff.1 hf
  have hfe : Topology.IsEmbedding f.toContinuousMap := f.isEmbedding
  refine ⟨.refl _ hfe, fun _ => f.surjective, fun p => F p.2, ?_, fun t y => ?_⟩
  · exact hF.comp (isPLOn_continuousAffineMap
      (ContinuousLinearMap.snd ℝ ℝ (s.ι → ℝ)).toContinuousAffineMap _) fun p hp => hp.2
  · simp [hFf]

/-- PL isotopy is symmetric: run the isotopy backwards. -/
theorem symm (hfg : s.IsPLIsotopic f g) : s.IsPLIsotopic g f := by
  obtain ⟨F, hsurj, G, hG, hGF⟩ := hfg
  refine ⟨F.symm, fun t => hsurj (σ t), fun p => G (-1 * p.1 + 1, p.2),
    hG.comp_affine_fst _ _ fun p hp => ⟨⟨?_, ?_⟩, hp.2⟩, fun t y => ?_⟩
  · linarith [hp.1.2]
  · linarith [hp.1.1]
  · simpa [neg_add_eq_sub] using hGF (σ t) y

/-- PL isotopy is transitive: run the two isotopies one after the other, each at double
speed. -/
theorem trans (hfg : s.IsPLIsotopic f g) (hgh : s.IsPLIsotopic g h) : s.IsPLIsotopic f h := by
  obtain ⟨F, hsurj, G, hG, hGF⟩ := hfg
  obtain ⟨F', hsurj', G', hG', hGF'⟩ := hgh
  -- The two isotopies agree at the junction, where both read `g`.
  have hjoin : ∀ z ∈ range fun y : Realization s.K => (y.val : s.ι → ℝ), G (1, z) = G' (0, z) := by
    rintro _ ⟨y, rfl⟩
    have h₁ := hGF 1 y
    have h₀ := hGF' 0 y
    simp only [Icc.coe_one, Icc.coe_zero, ContinuousMap.HomotopyWith.apply_one,
      ContinuousMap.HomotopyWith.apply_zero] at h₁ h₀
    rw [h₁, h₀]
  refine ⟨F.trans F', fun t z => ?_, _, hG.concat hG' hjoin, fun t y => ?_⟩
  · by_cases ht : (t : ℝ) ≤ 1 / 2
    · obtain ⟨x, hx⟩ := hsurj
        ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.property.1, ht⟩⟩ z
      exact ⟨x, by simpa only [ContinuousMap.HomotopyWith.trans_apply, ht, dite_true]⟩
    · obtain ⟨x, hx⟩ := hsurj' ⟨2 * t - 1,
        unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.property.2⟩⟩ z
      exact ⟨x, by simpa only [ContinuousMap.HomotopyWith.trans_apply, ht, dite_false]⟩
  · rw [ContinuousMap.HomotopyWith.trans_apply]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · simp only [ht, dite_true, ↓reduceIte, ← hGF]
    · simp only [ht, dite_false, ↓reduceIte, ← hGF']

/-- Composing on the right with a PL homeomorphism preserves PL isotopy: `F_t ∘ k` joins `f ∘ k`
to `g ∘ k`. -/
theorem mul_right (hfg : s.IsPLIsotopic f g) (hk : s.IsPLMap s k) :
    s.IsPLIsotopic (f * k) (g * k) := by
  obtain ⟨F, hsurj, G, hG, hGF⟩ := hfg
  obtain ⟨K, hK, hKk⟩ := isPLMap_iff.1 hk
  have hke : Topology.IsEmbedding k.toContinuousMap := k.isEmbedding
  refine ⟨(F.precomp k.toContinuousMap hke).cast (by ext; simp) (by ext; simp),
    fun t => ?_, fun p => G (p.1, K p.2), ?_, fun t y => ?_⟩
  · simp only [ContinuousMap.HomotopyWith.cast_apply, Isotopy.precomp_apply]
    exact (hsurj t).comp k.surjective
  · refine hG.comp ((isPLOn_id _).prodMap hK) ?_
    rintro ⟨t, z⟩ ⟨ht, y, rfl⟩
    exact ⟨ht, s.e.symm (k (s.e y)), (hKk y).symm⟩
  · simpa [hKk, Isotopy.precomp_apply] using hGF t (s.e.symm (k (s.e y)))

/-- Composing on the left with a PL homeomorphism preserves PL isotopy: `k ∘ F_t` joins `k ∘ f`
to `k ∘ g`. -/
theorem mul_left (hfg : s.IsPLIsotopic f g) (hk : s.IsPLMap s k) :
    s.IsPLIsotopic (k * f) (k * g) := by
  obtain ⟨F, hsurj, G, hG, hGF⟩ := hfg
  obtain ⟨K, hK, hKk⟩ := isPLMap_iff.1 hk
  have hke : Topology.IsEmbedding k.toContinuousMap := k.isEmbedding
  refine ⟨(F.postcomp k.toContinuousMap hke).cast (by ext; simp) (by ext; simp),
    fun t => ?_, fun p => K (G p), ?_, fun t y => ?_⟩
  · simp only [ContinuousMap.HomotopyWith.cast_apply, Isotopy.postcomp_apply]
    exact k.surjective.comp (hsurj t)
  · refine hK.comp hG ?_
    rintro ⟨t, z⟩ ⟨ht, y, rfl⟩
    exact ⟨s.e.symm (F (⟨t, ht⟩, s.e y)), (hGF ⟨t, ht⟩ y).symm⟩
  · simp [hGF, hKk, Isotopy.postcomp_apply]

end IsPLIsotopic

/-! ### PL isotopy to the identity -/

variable (s) in
/-- The PL homeomorphisms PL isotopic to the identity form a subgroup of the PL homeomorphisms.
It is normal (`TauCeti.PLStructure.plIsotopicToIdSubgroup.normal`). -/
def plIsotopicToIdSubgroup : Subgroup s.plHomeomorphSubgroup where
  carrier := {f | s.IsPLIsotopic f 1}
  one_mem' := IsPLIsotopic.refl s.isPLMap_id
  mul_mem' {f g} hf hg := by
    -- `F_t ∘ g` joins `f ∘ g` to `g`, and the second isotopy joins `g` to the identity.
    simpa using (IsPLIsotopic.mul_right hf g.property).trans hg
  inv_mem' {f} hf := by
    -- `f⁻¹ ∘ F_t` joins the identity to `f⁻¹`.
    simpa using (IsPLIsotopic.mul_left hf (f⁻¹).property).symm

/-- A PL homeomorphism lies in `plIsotopicToIdSubgroup s` exactly when it is PL isotopic to the
identity. -/
@[simp]
theorem mem_plIsotopicToIdSubgroup {f : s.plHomeomorphSubgroup} :
    f ∈ s.plIsotopicToIdSubgroup ↔ s.IsPLIsotopic f 1 :=
  Iff.rfl

/-- The PL homeomorphisms PL isotopic to the identity form a normal subgroup: `k ∘ F_t ∘ k⁻¹`
joins `k ∘ f ∘ k⁻¹` to the identity. -/
instance plIsotopicToIdSubgroup.normal : s.plIsotopicToIdSubgroup.Normal where
  conj_mem f hf k := by
    simpa using (IsPLIsotopic.mul_right (IsPLIsotopic.mul_left hf k.property) (k⁻¹).property)

end PLStructure

/-! ### The PL mapping class group -/

/-- The **PL mapping class group** of a PL structure `s`: its PL homeomorphisms modulo PL
isotopy. -/
def MappingClassGroupPL (s : PLStructure M n) : Type u :=
  s.plHomeomorphSubgroup ⧸ s.plIsotopicToIdSubgroup

namespace MappingClassGroupPL

variable (s : PLStructure M n)

instance : Group (MappingClassGroupPL s) :=
  inferInstanceAs (Group (s.plHomeomorphSubgroup ⧸ s.plIsotopicToIdSubgroup))

instance : Inhabited (MappingClassGroupPL s) := ⟨1⟩

/-- The quotient homomorphism sending a PL homeomorphism to its PL mapping class. -/
def mk : s.plHomeomorphSubgroup →* MappingClassGroupPL s :=
  QuotientGroup.mk' _

variable {s}

/-- Every PL mapping class is the class of a PL homeomorphism. -/
theorem mk_surjective : Surjective (mk s) :=
  QuotientGroup.mk'_surjective _

/-- The kernel of the quotient map is the subgroup of PL homeomorphisms PL isotopic to the
identity. -/
@[simp]
theorem ker_mk : (mk s).ker = s.plIsotopicToIdSubgroup :=
  QuotientGroup.ker_mk' _

/-- A PL homeomorphism represents the trivial PL mapping class exactly when it is PL isotopic to
the identity. -/
theorem mk_eq_one_iff {f : s.plHomeomorphSubgroup} : mk s f = 1 ↔ s.IsPLIsotopic f 1 := by
  rw [← MonoidHom.mem_ker, ker_mk, PLStructure.mem_plIsotopicToIdSubgroup]

/-- Two PL homeomorphisms have the same PL mapping class exactly when they are PL isotopic. -/
theorem mk_eq_mk_iff {f g : s.plHomeomorphSubgroup} : mk s f = mk s g ↔ s.IsPLIsotopic f g := by
  rw [← div_eq_one, ← map_div, mk_eq_one_iff, div_eq_mul_inv]
  -- Composing on the right with `g` or with `g⁻¹` moves between `f ∘ g⁻¹ ≃ id` and `f ≃ g`.
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa using h.mul_right g.property
  · simpa using h.mul_right (g⁻¹).property

section Lift

variable {G : Type*} [Group G]

/-- A homomorphism out of the PL homeomorphisms that is trivial on every PL homeomorphism PL
isotopic to the identity descends to the PL mapping class group. -/
def lift (φ : s.plHomeomorphSubgroup →* G)
    (hφ : ∀ f : s.plHomeomorphSubgroup, s.IsPLIsotopic f 1 → φ f = 1) :
    MappingClassGroupPL s →* G :=
  QuotientGroup.lift _ φ hφ

/-- The descended homomorphism sends the class of `f` to `φ f`. -/
@[simp]
theorem lift_mk (φ : s.plHomeomorphSubgroup →* G)
    (hφ : ∀ f : s.plHomeomorphSubgroup, s.IsPLIsotopic f 1 → φ f = 1)
    (f : s.plHomeomorphSubgroup) :
    lift φ hφ (mk s f) = φ f :=
  QuotientGroup.lift_mk' _ _ f

/-- The descended homomorphism composed with `mk` is `φ`. -/
@[simp]
theorem lift_comp_mk (φ : s.plHomeomorphSubgroup →* G)
    (hφ : ∀ f : s.plHomeomorphSubgroup, s.IsPLIsotopic f 1 → φ f = 1) :
    (lift φ hφ).comp (mk s) = φ :=
  MonoidHom.ext (lift_mk φ hφ)

/-- Two homomorphisms out of the PL mapping class group agreeing on every class `mk s f` are
equal. -/
@[ext]
theorem hom_ext {ψ ψ' : MappingClassGroupPL s →* G} (h : ψ.comp (mk s) = ψ'.comp (mk s)) :
    ψ = ψ' :=
  QuotientGroup.monoidHom_ext _ h

/-- The descended homomorphism is the only one whose composite with `mk` is `φ`. -/
theorem eq_lift_iff {φ : s.plHomeomorphSubgroup →* G}
    {hφ : ∀ f : s.plHomeomorphSubgroup, s.IsPLIsotopic f 1 → φ f = 1}
    {ψ : MappingClassGroupPL s →* G} : ψ = lift φ hφ ↔ ψ.comp (mk s) = φ :=
  ⟨fun h => h ▸ lift_comp_mk φ hφ, fun h => hom_ext (h.trans (lift_comp_mk φ hφ).symm)⟩

end Lift

variable (s) in
/-- The **forgetful homomorphism** from the PL to the topological mapping class group, induced
by the inclusion of the PL homeomorphisms. It is well defined because a PL isotopy is an
isotopy. -/
def toMappingClassGroupFull : MappingClassGroupPL s →* MappingClassGroupFull M :=
  lift ((MappingClassGroupFull.mk M).comp s.plHomeomorphSubgroup.subtype) fun _ hf =>
    MappingClassGroupFull.mk_eq_one_iff.2 hf.isotopic

/-- The forgetful homomorphism sends the PL class of `f` to its topological class. -/
@[simp]
theorem toMappingClassGroupFull_mk (f : s.plHomeomorphSubgroup) :
    toMappingClassGroupFull s (mk s f) = MappingClassGroupFull.mk M f :=
  lift_mk _ _ f

/-- The forgetful homomorphism is injective exactly when isotopic PL homeomorphisms are
PL isotopic. -/
theorem toMappingClassGroupFull_injective_iff :
    Injective (toMappingClassGroupFull s) ↔
      ∀ f g : s.plHomeomorphSubgroup,
        Isotopic f.val.toContinuousMap g.val.toContinuousMap → s.IsPLIsotopic f g := by
  rw [Injective, mk_surjective.forall₂]
  simp only [toMappingClassGroupFull_mk, MappingClassGroupFull.mk_eq_mk_iff, mk_eq_mk_iff]

/-- The forgetful homomorphism is surjective exactly when every homeomorphism is isotopic to a PL
homeomorphism. -/
theorem toMappingClassGroupFull_surjective_iff :
    Surjective (toMappingClassGroupFull s) ↔
      ∀ f : M ≃ₜ M, ∃ g : s.plHomeomorphSubgroup,
        Isotopic g.val.toContinuousMap f.toContinuousMap := by
  rw [Surjective, MappingClassGroupFull.mk_surjective.forall]
  simp only [mk_surjective.exists, toMappingClassGroupFull_mk, MappingClassGroupFull.mk_eq_mk_iff]

end MappingClassGroupPL

end TauCeti
