/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import TauCeti.RepresentationTheory.BrauerNesbitt
public import TauCeti.RepresentationTheory.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Jacobson.Semiprimary
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple
import TauCeti.RepresentationTheory.AsAlgebraHom

/-!
# Semisimple representations from finitely generated subgroups

Let `k` be a field, `G` a group and `χ` a function from `G` to the polynomials over `k`. This file
proves that `χ` is the characteristic polynomial of a semisimple representation of `G` on a
finite-dimensional space `V` as soon as its restriction to each finitely generated subgroup is the
characteristic polynomial of a representation on `V`. The result holds for monoids and in every
characteristic. No compatibility between the representations of the subgroups is assumed.

The proof is the extremal tuple argument for pseudocharacters, for the general linear group. Among
the representations of a submonoid `H` with characteristic polynomials `χ`, one with an image
algebra of minimal dimension is semisimple. Choose a finitely generated `H₀` for which this minimal
dimension is maximal, with representation `σ₀`. Then every larger finitely generated `H` has exactly
one representation that extends `σ₀`, has characteristic polynomials `χ` and takes values in the
image algebra of `σ₀`. These extensions are compatible and give the representation of `G`.

## Main results

* `Representation.asAlgebraHom_eq_zero_of_charpoly_eq`: an element of the monoid algebra that acts
  by zero through `ρ` acts by zero through every semisimple representation with the same
  characteristic polynomials.
* `Representation.isSemisimpleRepresentation_of_finrank_range_le`: if the image algebra of `ρ` is
  not larger than that of a semisimple representation with the same characteristic polynomials,
  then `ρ` is semisimple.
* `Representation.exists_isSemisimpleRepresentation_charpoly_eq`: the semisimplification, realized
  on the same vector space.
* `Representation.exists_charpoly_eq_of_forall_fg` and
  `Representation.exists_charpoly_eq_of_forall_subgroup_fg`: the passage from finitely generated
  submonoids or subgroups to the whole monoid or group.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, proof of Proposition 11.7.
* G. Böckle, M. Harris, C. Khare and J. Thorne, *`Ĝ`-local systems on smooth projective curves are
  potentially automorphic*, Acta Math. 223 (2019), 1–111, Theorem 4.5.
* J. Quast, *Deformations of G-valued pseudocharacters*, arXiv:2310.14886 (2023), Theorem 3.7.
-/

public section

open scoped MonoidAlgebra

namespace Representation

variable {k G V W : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- **Semisimplification adds linear relations and loses none.** An element of the monoid algebra
that acts by zero through `ρ` acts by zero through every semisimple representation with the same
characteristic polynomials. -/
theorem asAlgebraHom_eq_zero_of_charpoly_eq {ρ : Representation k G V} {σ : Representation k G W}
    [σ.IsSemisimpleRepresentation] (h : ∀ g, (ρ g).charpoly = (σ g).charpoly) {a : k[G]}
    (ha : ρ.asAlgebraHom a = 0) : σ.asAlgebraHom a = 0 := by
  have hfin : Module.finrank k V = Module.finrank k W := by
    simpa only [LinearMap.charpoly_natDegree] using congrArg Polynomial.natDegree (h 1)
  have := isSemisimpleRing_range_asAlgebraHom σ
  let x : σ.asAlgebraHom.range := σ.asAlgebraHom.rangeRestrict a
  have hx : x ∈ Ideal.jacobson (⊥ : Ideal σ.asAlgebraHom.range) := by
    refine Ideal.mem_jacobson_iff.mpr fun y ↦ ?_
    obtain ⟨b, rfl⟩ := σ.asAlgebraHom.rangeRestrict_surjective y
    have hnil : IsNilpotent (σ.asAlgebraHom.rangeRestrict b * x) := by
      refine (IsNilpotent.map_iff (f := σ.asAlgebraHom.range.val) Subtype.val_injective).mp ?_
      have hba : σ.asAlgebraHom.range.val (σ.asAlgebraHom.rangeRestrict b * x) =
          σ.asAlgebraHom (b * a) := (map_mul σ.asAlgebraHom b a).symm
      rw [hba, LinearMap.isNilpotent_iff_charpoly, ← charpoly_asAlgebraHom_eq_of_charpoly_eq ρ σ h,
        map_mul, ha, mul_zero, LinearMap.charpoly_zero, hfin]
    obtain ⟨u, hu⟩ := hnil.isUnit_add_one
    refine ⟨(u⁻¹ : _ˣ), ?_⟩
    rw [Ideal.mem_bot, mul_assoc, ← mul_add_one, ← hu, Units.inv_mul, sub_self]
  rw [Ideal.jacobson_bot, IsSemisimpleRing.jacobson_eq_bot, Ideal.mem_bot] at hx
  exact congrArg Subtype.val hx

/-- A representation is semisimple if its image algebra has at most the dimension of the image
algebra of a semisimple representation with the same characteristic polynomials. -/
theorem isSemisimpleRepresentation_of_finrank_range_le {ρ : Representation k G V}
    {σ : Representation k G W} [σ.IsSemisimpleRepresentation]
    (h : ∀ g, (ρ g).charpoly = (σ g).charpoly)
    (hle : Module.finrank k ρ.asAlgebraHom.range ≤ Module.finrank k σ.asAlgebraHom.range) :
    ρ.IsSemisimpleRepresentation := by
  -- The action through `σ` factors through the image algebra of `ρ`.
  let r : k[G] →+* ρ.asAlgebraHom.range := ρ.asAlgebraHom.rangeRestrict
  let s : k[G] →+* σ.asAlgebraHom.range := σ.asAlgebraHom.rangeRestrict
  have hr : Function.Surjective r := ρ.asAlgebraHom.rangeRestrict_surjective
  have hker : RingHom.ker r ≤ RingHom.ker s := fun a ha ↦ Subtype.ext
    (asAlgebraHom_eq_zero_of_charpoly_eq h (congrArg Subtype.val ha))
  let g := r.liftOfSurjective hr ⟨s, hker⟩
  have hg (a : k[G]) : g (r a) = s a := r.liftOfSurjective_comp_apply hr ⟨s, hker⟩ a
  let f : ρ.asAlgebraHom.range →ₐ[k] σ.asAlgebraHom.range :=
    { g with
      commutes' c := by
        have h₁ : r (algebraMap k k[G] c) = algebraMap k _ c :=
          ρ.asAlgebraHom.rangeRestrict.commutes c
        have h₂ : s (algebraMap k k[G] c) = algebraMap k _ c :=
          σ.asAlgebraHom.rangeRestrict.commutes c
        exact h₁ ▸ (hg _).trans h₂ }
  have hf : Function.Surjective f := fun y ↦ by
    obtain ⟨a, rfl⟩ := σ.asAlgebraHom.rangeRestrict_surjective y
    exact ⟨r a, hg a⟩
  have hinj : Function.Injective f := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := f.toLinearMap)
    (hle.antisymm (LinearMap.finrank_le_finrank_of_surjective (f := f.toLinearMap) hf))).mpr hf
  have := isSemisimpleRing_range_asAlgebraHom σ
  have := (AlgEquiv.ofBijective f ⟨hinj, hf⟩).symm.toRingEquiv.isSemisimpleRing
  exact isSemisimpleRepresentation_of_isSemisimpleRing_range_asAlgebraHom ρ

/-- Every finite-dimensional representation has the characteristic polynomials of a semisimple
representation on the same vector space. -/
theorem exists_isSemisimpleRepresentation_charpoly_eq (ρ : Representation k G V) :
    ∃ σ : Representation k G V, σ.IsSemisimpleRepresentation ∧
      ∀ g, (σ g).charpoly = (ρ g).charpoly := by
  let e : TauCeti.semisimplification k[G] ρ.asModule ≃ₗ[k] V :=
    LinearEquiv.ofFinrankEq _ _ ρ.finrank_semisimplification
  let σ : Representation k G V := (e.conjAlgEquiv k : _ →* _).comp ρ.semisimplification
  let E : ρ.semisimplification.Equiv σ := .mk e fun g ↦ by
    ext v
    simp [σ]
  exact ⟨σ, E.toIntertwiningMap.isSemisimpleRepresentation_of_surjective e.surjective, fun g ↦
    (E.charpoly_apply_eq g).symm.trans (ρ.charpoly_semisimplification_apply g)⟩

/-- `σ` has the characteristic polynomials `χ`, and the dimension of its image algebra is minimal
with this property. -/
private def IsMinimal {H : Submonoid G} (χ : G → Polynomial k) (σ : Representation k H V) : Prop :=
  (∀ h, (σ h).charpoly = χ h) ∧ ∀ τ : Representation k H V, (∀ h, (τ h).charpoly = χ h) →
    Module.finrank k σ.asAlgebraHom.range ≤ Module.finrank k τ.asAlgebraHom.range

/-- A minimal representation is semisimple. -/
private theorem IsMinimal.isSemisimpleRepresentation {H : Submonoid G} {χ : G → Polynomial k}
    {σ : Representation k H V} (hσ : IsMinimal χ σ) : σ.IsSemisimpleRepresentation := by
  obtain ⟨τ, _, hτ⟩ := σ.exists_isSemisimpleRepresentation_charpoly_eq
  exact isSemisimpleRepresentation_of_finrank_range_le (fun g ↦ (hτ g).symm)
    (hσ.2 τ fun h ↦ (hτ h).trans (hσ.1 h))

/-- If `χ` is realized on `H`, then it is realized by a minimal representation. -/
private theorem exists_isMinimal {H : Submonoid G} {χ : G → Polynomial k}
    (h : ∃ σ : Representation k H V, ∀ h, (σ h).charpoly = χ h) :
    ∃ σ : Representation k H V, IsMinimal χ σ := by
  obtain ⟨σ, hσ, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun σ : Representation k H V ↦ ∀ h, (σ h).charpoly = χ h)
    (fun σ ↦ Module.finrank k σ.asAlgebraHom.range) h
  exact ⟨σ, hσ, fun τ hτ ↦ (le_total _ _).elim id fun hle ↦ hmin hτ hle⟩

/-- `σ` on `H` extends `σ₀` on `H₀`, inside the image algebra of `σ₀`. -/
private structure Extends (χ : G → Polynomial k) {H₀ H : Submonoid G} (σ₀ : Representation k H₀ V)
    (hle : H₀ ≤ H) (σ : Representation k H V) : Prop where
  charpoly (h : H) : (σ h).charpoly = χ h
  apply_inclusion (h : H₀) : σ (Submonoid.inclusion hle h) = σ₀ h
  mem (h : H) : σ h ∈ σ₀.asAlgebraHom.range

section Extends

variable {χ : G → Polynomial k} {H₀ H : Submonoid G} {σ₀ : Representation k H₀ V} {hle : H₀ ≤ H}
  {σ τ : Representation k H V}

omit [FiniteDimensional k V] in
private theorem range_comp_le {M N : Type*} [Monoid M] [Monoid N] (i : M →* N)
    {ρ : Representation k M V} {σ : Representation k N V} (h : ∀ m, σ (i m) = ρ m) :
    ρ.asAlgebraHom.range ≤ σ.asAlgebraHom.range := by
  rw [range_asAlgebraHom_eq_adjoin, range_asAlgebraHom_eq_adjoin]
  refine Algebra.adjoin_mono (Set.range_subset_iff.mpr fun m ↦ ?_)
  exact h m ▸ Set.mem_range_self (i m)

private theorem isSemisimpleRepresentation_of_mem {M N : Type*} [Monoid M] [Monoid N] (i : M →* N)
    {ρ : Representation k M V} [ρ.IsSemisimpleRepresentation] {σ : Representation k N V}
    (h : ∀ m, σ (i m) = ρ m) (hmem : ∀ n, σ n ∈ ρ.asAlgebraHom.range) :
    σ.IsSemisimpleRepresentation := by
  have hr : σ.asAlgebraHom.range = ρ.asAlgebraHom.range := by
    refine le_antisymm ?_ (range_comp_le i h)
    rw [range_asAlgebraHom_eq_adjoin σ]
    exact Algebra.adjoin_le (Set.range_subset_iff.mpr hmem)
  have : IsSemisimpleRing σ.asAlgebraHom.range := hr ▸ isSemisimpleRing_range_asAlgebraHom ρ
  exact isSemisimpleRepresentation_of_isSemisimpleRing_range_asAlgebraHom σ

/-- There is at most one extension of a semisimple `σ₀`: an equivalence between two of them commutes
with the image algebra of `σ₀`. -/
private theorem Extends.unique [σ₀.IsSemisimpleRepresentation] (hσ : Extends χ σ₀ hle σ)
    (hτ : Extends χ σ₀ hle τ) : σ = τ := by
  have := isSemisimpleRepresentation_of_mem _ hσ.apply_inclusion hσ.mem
  have := isSemisimpleRepresentation_of_mem _ hτ.apply_inclusion hτ.mem
  obtain ⟨e⟩ := nonempty_equiv_of_charpoly_eq_of_isSemisimpleRepresentation σ τ fun h ↦
    (hσ.charpoly h).trans (hτ.charpoly h).symm
  let E : Module.End k V := e.toLinearEquiv.toLinearMap
  have hE (h : H) : E * σ h = τ h * E := e.isIntertwining' h
  have hcomm : σ₀.asAlgebraHom.range ≤ Subalgebra.centralizer k {E} := by
    rw [range_asAlgebraHom_eq_adjoin]
    refine Algebra.adjoin_le (Set.range_subset_iff.mpr fun h ↦ ?_)
    rintro _ rfl
    have := hE (Submonoid.inclusion hle h)
    rwa [hσ.apply_inclusion, hτ.apply_inclusion] at this
  refine MonoidHom.ext fun h ↦ LinearMap.ext fun v ↦ ?_
  obtain ⟨w, rfl⟩ := e.toLinearEquiv.surjective v
  have h1 : σ h * E = E * σ h := 
    (hcomm (hσ.mem h) E rfl).symm
  exact LinearMap.congr_fun (h1.trans (hE h)) w

private theorem Extends.comp_inclusion {H' : Submonoid G} {hle' : H₀ ≤ H'}
    (hσ : Extends χ σ₀ hle σ) (h : H' ≤ H) :
    Extends χ σ₀ hle' (σ.comp (Submonoid.inclusion h)) where
  charpoly x := hσ.charpoly (Submonoid.inclusion h x)
  apply_inclusion x := hσ.apply_inclusion x
  mem x := hσ.mem (Submonoid.inclusion h x)

end Extends

/-- If the minimal dimension for `H` is not larger than that for `H₀`, then a conjugate of the
minimal representation of `H` extends `σ₀`. -/
private theorem exists_extends {χ : G → Polynomial k} {H₀ H : Submonoid G}
    {σ₀ : Representation k H₀ V} (h₀ : IsMinimal χ σ₀) (hle : H₀ ≤ H) {σ : Representation k H V}
    (hσ : IsMinimal χ σ)
    (hdim : Module.finrank k σ.asAlgebraHom.range ≤ Module.finrank k σ₀.asAlgebraHom.range) :
    ∃ τ : Representation k H V, Extends χ σ₀ hle τ := by
  let r : Representation k H₀ V := σ.comp (Submonoid.inclusion hle)
  have hr : r.asAlgebraHom.range ≤ σ.asAlgebraHom.range :=
    range_comp_le (Submonoid.inclusion hle) fun _ ↦ rfl
  have hrc (h : H₀) : (r h).charpoly = χ h := hσ.1 _
  have := h₀.isSemisimpleRepresentation
  have := isSemisimpleRepresentation_of_finrank_range_le (ρ := r) (σ := σ₀)
    (fun h ↦ (hrc h).trans (h₀.1 h).symm) 
    ((Submodule.finrank_mono (s := r.asAlgebraHom.range.toSubmodule)
      (t := σ.asAlgebraHom.range.toSubmodule) hr).trans hdim)
  obtain ⟨e⟩ := nonempty_equiv_of_charpoly_eq_of_isSemisimpleRepresentation r σ₀ fun h ↦
    (hrc h).trans (h₀.1 h).symm
  have heq : r.asAlgebraHom.range = σ.asAlgebraHom.range :=
    Subalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le hr (hdim.trans (h₀.2 r hrc)))
  let c := e.toLinearEquiv.conjAlgEquiv k
  have hc (h : H₀) : c (r h) = σ₀ h := LinearMap.ext fun v ↦ by
    obtain ⟨w, rfl⟩ := e.toLinearEquiv.surjective v
    change e (r h (e.toLinearEquiv.symm (e.toLinearEquiv w))) = σ₀ h (e w)
    rw [LinearEquiv.symm_apply_apply]
    exact LinearMap.congr_fun (e.isIntertwining' h) w
  refine ⟨(c : _ →* _).comp σ, fun h ↦ ?_, fun h ↦ hc h, fun h ↦ ?_⟩
  · exact (LinearEquiv.charpoly_conj e.toLinearEquiv (σ h)).trans (hσ.1 h)
  · have hm : σ h ∈ Algebra.adjoin k (Set.range r) := by
      rw [← range_asAlgebraHom_eq_adjoin, heq, range_asAlgebraHom_eq_adjoin]
      exact Algebra.subset_adjoin ⟨h, rfl⟩
    have hmap : (Algebra.adjoin k (Set.range r)).map c.toAlgHom ≤ σ₀.asAlgebraHom.range := by
      rw [← Algebra.adjoin_image, range_asAlgebraHom_eq_adjoin]
      refine Algebra.adjoin_mono ?_
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, (hc x).symm⟩
    exact hmap ⟨_, hm, rfl⟩

/-- **Reconstruction from finitely generated submonoids.** If the restriction of `χ` to each
finitely generated submonoid is the characteristic polynomial of a representation on `V`, then `χ`
is the characteristic polynomial of a semisimple representation of the whole monoid on `V`. -/
theorem exists_charpoly_eq_of_forall_fg (χ : G → Polynomial k)
    (h : ∀ H : Submonoid G, H.FG → ∃ σ : Representation k H V, ∀ x, (σ x).charpoly = χ x) :
    ∃ ρ : Representation k G V, ρ.IsSemisimpleRepresentation ∧ ∀ g, (ρ g).charpoly = χ g := by
  let dim (p : Σ H : Submonoid G, Representation k H V) := Module.finrank k p.2.asAlgebraHom.range
  have hbound (p) : dim p ≤ Module.finrank k (Module.End k V) := 
    Submodule.finrank_le p.2.asAlgebraHom.range.toSubmodule
  obtain ⟨⟨H₀, σ₀⟩, ⟨hfg, h₀⟩, hmax⟩ := exists_minimalFor_of_wellFoundedLT
    (fun p : Σ H : Submonoid G, Representation k H V ↦ p.1.FG ∧ IsMinimal χ p.2)
    (fun p ↦ Module.finrank k (Module.End k V) - dim p) <| by
      obtain ⟨σ, hσ⟩ := exists_isMinimal (h ⊥ Submonoid.FG.bot)
      exact ⟨⟨⊥, σ⟩, Submonoid.FG.bot, hσ⟩
  have := h₀.isSemisimpleRepresentation
  have hext (H : Submonoid G) (hH : H.FG) (hle : H₀ ≤ H) :
      ∃ τ : Representation k H V, Extends χ σ₀ hle τ := by
    obtain ⟨σ, hσ⟩ := exists_isMinimal (h H hH)
    refine exists_extends h₀ hle hσ ?_
    have h1 := hmax (j := ⟨H, σ⟩) ⟨hH, hσ⟩
    have h2 := hbound ⟨H, σ⟩
    change dim ⟨H, σ⟩ ≤ dim ⟨H₀, σ₀⟩
    change _ - dim ⟨H, σ⟩ ≤ _ - dim ⟨H₀, σ₀⟩ → _ - dim ⟨H₀, σ₀⟩ ≤ _ - dim ⟨H, σ⟩ at h1
    omega
  let H (g : G) : Submonoid G := H₀ ⊔ Submonoid.closure {g}
  have hHg (g : G) : g ∈ H g :=
    (le_sup_right : _ ≤ H g) (Submonoid.subset_closure (Set.mem_singleton g))
  have hHfg (g : G) : (H g).FG := 
    hfg.sup ((Submonoid.fg_iff _).mpr ⟨{g}, rfl, Set.finite_singleton g⟩)
  choose τ hτ using fun g ↦ hext (H g) (hHfg g) le_sup_left
  have key {K : Submonoid G} {hK : H₀ ≤ K} {σ : Representation k K V} (hσ : Extends χ σ₀ hK σ)
      (g : G) (hg : g ∈ K) : τ g ⟨g, hHg g⟩ = σ ⟨g, hg⟩ := by
    have hle : H g ≤ K := sup_le hK ((Submonoid.closure_singleton_le_iff_mem _ _).mpr hg)
    rw [(hτ g).unique (hσ.comp_inclusion hle)]
    rfl
  let ρ : Representation k G V :=
    { toFun g := τ g ⟨g, hHg g⟩
      map_one' := (key (hτ 1) 1 (one_mem _)).trans (map_one (τ 1))
      map_mul' g g' := by
        obtain ⟨σ, hσ⟩ := hext (H g ⊔ H g') ((hHfg g).sup (hHfg g')) (le_sup_left.trans le_sup_left)
        have hg : g ∈ H g ⊔ H g' := (le_sup_left : H g ≤ _) (hHg g)
        have hg' : g' ∈ H g ⊔ H g' := (le_sup_right : H g' ≤ _) (hHg g')
        rw [key hσ g hg, key hσ g' hg', key hσ _ (mul_mem hg hg'), ← map_mul]
        rfl }
  refine ⟨ρ, ?_, fun g ↦ (hτ g).charpoly ⟨g, hHg g⟩⟩
  exact isSemisimpleRepresentation_of_mem H₀.subtype
    (fun h ↦ (hτ h).apply_inclusion h) fun g ↦ (hτ g).mem _

/-- **Reconstruction from finitely generated subgroups**: the version of
`Representation.exists_charpoly_eq_of_forall_fg` for groups. -/
theorem exists_charpoly_eq_of_forall_subgroup_fg {Γ : Type*} [Group Γ] (χ : Γ → Polynomial k)
    (h : ∀ H : Subgroup Γ, H.FG → ∃ σ : Representation k H V, ∀ x, (σ x).charpoly = χ x) :
    ∃ ρ : Representation k Γ V, ρ.IsSemisimpleRepresentation ∧ ∀ g, (ρ g).charpoly = χ g := by
  refine exists_charpoly_eq_of_forall_fg χ ?_
  intro H hH
  obtain ⟨s, rfl, hs⟩ := H.fg_iff.mp hH
  obtain ⟨σ, hσ⟩ := h (Subgroup.closure s) ((Subgroup.fg_iff _).mpr ⟨s, rfl, hs⟩)
  have hle : Submonoid.closure s ≤ (Subgroup.closure s).toSubmonoid :=
    Submonoid.closure_le.mpr Subgroup.subset_closure
  exact ⟨σ.comp (Submonoid.inclusion hle), fun x ↦ hσ (Submonoid.inclusion hle x)⟩

end Representation
