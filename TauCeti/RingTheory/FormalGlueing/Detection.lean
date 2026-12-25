/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGlueing.Torsion
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import TauCeti.Algebra.Module.Torsion.PrimaryComponent
public import TauCeti.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Joint detection in formal glueing

Let `R → S` be flat, let `G` be a finite set of elements of `R`, and suppose the induced map
`R/I → S/IS` is bijective, where `I = (G)`. An element of any `R`-module is zero if it is zero
both after base change to `S` and after localization at every element of `G`. Consequently,
injectivity, surjectivity and bijectivity of module maps can be tested on these pieces.

The element criterion proves injectivity of the first map in the formal-glueing complex
`0 → M → (S ⊗ M) × ∏ M_g → ⋯`. It does not assert exactness at the next term, which additionally
requires existence of a lift of compatible local elements. The map-detection criteria allow
one to check a proposed reconstruction isomorphism on the same pieces.

For a single element `f`, flatness of `R → S` can be traded for bijectivity of
`R ⧸ (fⁿ) → S ⧸ (fⁿS)` for every `n`, as for a glueing pair, using that `f`-power torsion modules
are unchanged by such a base change (`TauCeti.tensorProduct_mk_bijective_of_isTorsion'`). Then a
module whose extensions to `S` and to a localization `R_f` vanish is zero
(`TauCeti.subsingleton_of_baseChange_and_localized_of_quotientMap_bijective`), and a linear map
to a flat module is bijective as soon as its extensions to `S` and `R_f` are
(`LinearMap.bijective_of_baseChange_and_localized_of_quotientMap_bijective`). Flatness of the
target is needed there: the unit `M → sections (Can M)` of a non-glueable module (Stacks,
Example 15.92.12) has bijective extensions but is not injective.

## References

* [Stacks Project, Lemma 15.91.9](https://stacks.math.columbia.edu/tag/05EK), injectivity of the
  first map, using the ideal-power torsion comparison of Lemma 15.91.3 (05EC).
-/

public section

open TensorProduct Function

namespace TauCeti

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
  {G : Finset R}
  (hG : Bijective (Ideal.quotientMap ((Ideal.span (G : Set R)).map (algebraMap R S))
    (algebraMap R S) Ideal.le_comap_map))
  {M : Type*} [AddCommGroup M] [Module R M]

include hG

/-- An element is zero if it vanishes after formal-glueing base change and on each principal
open of the complement. No finiteness assumption on the module is needed. -/
theorem eq_zero_of_one_tmul_eq_zero_of_localized (m : M) (hS : (1 : S) ⊗ₜ[R] m = 0)
    (hloc : ∀ g ∈ G, LocalizedModule.mkLinearMap (.powers g) M m = 0) : m = 0 := by
  have hm : m ∈ (Ideal.span (G : Set R)).primaryComponent M := by
    refine (Ideal.mem_primaryComponent_span_iff G).mpr fun g hg ↦ ?_
    obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (.powers g)
      (LocalizedModule.mkLinearMap (.powers g) M)).mp (hloc g hg)
    obtain ⟨n, hn⟩ := s.property
    exact ⟨n, by simpa only [Submonoid.smul_def, ← hn] using hs⟩
  have hfg : (Ideal.span (G : Set R)).FG := ⟨G, rfl⟩
  let e := primaryComponentEquivTensorProduct (M := M) hG hfg
  have he : e ⟨m, hm⟩ = 0 := Subtype.ext <|
    (coe_primaryComponentEquivTensorProduct_apply hG hfg ⟨m, hm⟩).trans hS
  exact congrArg Subtype.val (e.injective (he.trans (map_zero e).symm))

/-- A module is zero if its base change and each principal localization in the
formal-glueing cover are zero. No finite generation of the module is required. -/
theorem subsingleton_of_baseChange_and_localized [Subsingleton (S ⊗[R] M)]
    (hloc : ∀ g ∈ G, Subsingleton (LocalizedModule (.powers g) M)) : Subsingleton M := by
  refine (subsingleton_iff_forall_eq 0).mpr fun m ↦ ?_
  apply eq_zero_of_one_tmul_eq_zero_of_localized hG m (Subsingleton.elim _ _)
  intro g hg
  have := hloc g hg
  exact Subsingleton.elim _ _

/-- **Injectivity of the formal-glueing augmentation.** A module embeds into the product of
its base change and its principal localizations. This is the first exactness assertion in
Stacks 05EK, not the assertion that all compatible local elements have a global lift. -/
@[stacks 05EK "injectivity of the first map"]
theorem injective_mk_prod_pi_mkLinearMap :
    Injective ((TensorProduct.mk R S M 1).prod
      (LinearMap.pi fun g : G ↦ LocalizedModule.mkLinearMap (.powers (g : R)) M)) := by
  refine (injective_iff_map_eq_zero _).mpr fun m hm ↦ ?_
  exact eq_zero_of_one_tmul_eq_zero_of_localized hG m (congrArg Prod.fst hm)
    (fun g hg ↦ congrFun (congrArg Prod.snd hm) ⟨g, hg⟩)

end TauCeti

namespace TauCeti

/-! ### Detection without flatness, for a single principal ideal -/

section Torsion

variable {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R'] {f : R}
  {X : Type*} [AddCommGroup X] [Module R X]

variable (hq : ∀ n : ℕ, Function.Bijective (Ideal.quotientMap
  ((Ideal.span {f ^ n}).map (algebraMap R R')) (algebraMap R R') Ideal.le_comap_map))
include hq

variable {R₂ : Type*} [CommRing R₂] [Algebra R R₂] [IsLocalization.Away f R₂]

/-- If `R → R'` induces isomorphisms `R ⧸ (fⁿ) ≃ R' ⧸ (f'ⁿ)` for every `n`, for instance for a
glueing pair, then a module whose extensions of scalars to `R'` and to `R_f` vanish is zero. -/
theorem subsingleton_of_baseChange_and_localized_of_quotientMap_bijective
    (h' : Subsingleton (R' ⊗[R] X)) (h₂ : Subsingleton (R₂ ⊗[R] X)) : Subsingleton X := by
  have hX : Module.IsTorsion' X (Submonoid.powers f) := fun x ↦
    let ⟨r, hr, h⟩ := (IsLocalizedModule.subsingleton_iff (.powers f)
      (TensorProduct.mk R R₂ X 1)).mp h₂ x
    ⟨⟨r, hr⟩, h⟩
  exact ⟨fun x y ↦ (tensorProduct_mk_bijective_of_isTorsion' hq hX).1 (Subsingleton.elim _ _)⟩

end Torsion

end TauCeti

namespace LinearMap

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
  {G : Finset R}
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Injectivity can be tested after a flat base change that preserves `R/(G)`, together with
localization at the generators of `(G)`. -/
theorem injective_iff_baseChange_and_localized (f : M →ₗ[R] N)
    (hG : Bijective (Ideal.quotientMap ((Ideal.span (G : Set R)).map (algebraMap R S))
      (algebraMap R S) Ideal.le_comap_map)) :
    Injective f ↔ Injective (f.baseChange S) ∧
      ∀ g ∈ G, Injective (LocalizedModule.map (.powers g) f) := by
  refine ⟨fun hf ↦ ⟨Module.Flat.lTensor_preserves_injective_linearMap f hf,
    fun g _ ↦ LocalizedModule.map_injective _ f hf⟩, ?_⟩
  rintro ⟨hS, hloc⟩
  refine (injective_iff_map_eq_zero _).mpr fun m hm ↦ ?_
  apply TauCeti.eq_zero_of_one_tmul_eq_zero_of_localized hG m
  · apply (injective_iff_map_eq_zero _).mp hS
    simp [hm]
  · intro g hg
    apply (injective_iff_map_eq_zero _).mp (hloc g hg)
    simp [hm]

/-- Surjectivity can be tested on the formal-glueing pieces, without finite generation of
either module. -/
theorem surjective_iff_baseChange_and_localized (f : M →ₗ[R] N)
    (hG : Bijective (Ideal.quotientMap ((Ideal.span (G : Set R)).map (algebraMap R S))
      (algebraMap R S) Ideal.le_comap_map)) :
    Surjective f ↔ Surjective (f.baseChange S) ∧
      ∀ g ∈ G, Surjective (LocalizedModule.map (.powers g) f) := by
  refine ⟨fun hf ↦ ⟨f.lTensor_surjective S hf,
    fun g _ ↦ LocalizedModule.map_surjective _ f hf⟩, ?_⟩
  rintro ⟨hS, hloc⟩
  have : Subsingleton (S ⊗[R] (N ⧸ f.range)) :=
    (Submodule.baseChange_eq_top_iff_subsingleton S f.range).mp (by
      rw [← LinearMap.range_baseChange]
      exact LinearMap.range_eq_top.mpr hS)
  have : Subsingleton (N ⧸ f.range) :=
    TauCeti.subsingleton_of_baseChange_and_localized hG fun g hg ↦
      (f.localizedMap_surjective_iff_subsingleton_localized_coker (.powers g)).mp (hloc g hg)
  intro n
  simpa using (Subsingleton.elim (f.range.mkQ n) 0)

/-- A module map is an isomorphism if and only if it is an isomorphism on every
formal-glueing piece. -/
theorem bijective_iff_baseChange_and_localized (f : M →ₗ[R] N)
    (hG : Bijective (Ideal.quotientMap ((Ideal.span (G : Set R)).map (algebraMap R S))
      (algebraMap R S) Ideal.le_comap_map)) :
    Bijective f ↔ Bijective (f.baseChange S) ∧
      ∀ g ∈ G, Bijective (LocalizedModule.map (.powers g) f) := by
  simp only [Bijective, f.injective_iff_baseChange_and_localized hG,
    f.surjective_iff_baseChange_and_localized hG, forall_and]
  tauto

/-- If `R → R'` induces isomorphisms `R ⧸ (fⁿ) ≃ R' ⧸ (f'ⁿ)` for every `n`, for instance for a
glueing pair, then an `R`-linear map `g : M → N` to a flat module is bijective as soon as its
extensions of scalars `R' ⊗[R] M → R' ⊗[R] N` and `R_f ⊗[R] M → R_f ⊗[R] N` are. This needs no
flatness of `R → R'`, unlike `LinearMap.bijective_iff_baseChange_and_localized`. -/
theorem bijective_of_baseChange_and_localized_of_quotientMap_bijective {R' R₂ : Type*}
    [CommRing R'] [Algebra R R'] [CommRing R₂] [Algebra R R₂] {f : R} [IsLocalization.Away f R₂]
    [Module.Flat R N]
    (g : M →ₗ[R] N)
    (hq : ∀ n : ℕ, Bijective (Ideal.quotientMap
      ((Ideal.span {f ^ n}).map (algebraMap R R')) (algebraMap R R') Ideal.le_comap_map))
    (h' : Bijective (g.baseChange R')) (h₂ : Bijective (g.baseChange R₂)) : Bijective g := by
  -- Both extensions of the cokernel of `g` vanish.
  have hs : Surjective g := by
    rw [← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff]
    refine TauCeti.subsingleton_of_baseChange_and_localized_of_quotientMap_bijective hq
      (R₂ := R₂) ?_ ?_ <;>
    · refine (Submodule.baseChange_eq_top_iff_subsingleton _ (LinearMap.range g)).mp ?_
      rw [← LinearMap.range_baseChange]
      exact LinearMap.range_eq_top.mpr (by first | exact h'.2 | exact h₂.2)
  -- Since `N` is flat, both extensions of the kernel of `g` inject into those of `M`, where
  -- they are killed by the injective extensions of `g`.
  rw [LinearMap.baseChange_eq_lTensor] at h' h₂
  refine ⟨?_, hs⟩
  rw [← LinearMap.ker_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  refine TauCeti.subsingleton_of_baseChange_and_localized_of_quotientMap_bijective hq
    (R₂ := R₂) ?_ ?_ <;>
  · refine subsingleton_of_forall_eq 0 fun y ↦ LinearMap.lTensor_injective_of_exact_of_flat g hs _
      Subtype.val_injective (LinearMap.exact_subtype_ker_map g) _ ?_
    refine (show Injective (g.lTensor _) by first | exact h'.1 | exact h₂.1) ?_
    rw [← LinearMap.lTensor_comp_apply, LinearMap.comp_ker_subtype, LinearMap.lTensor_zero,
      LinearMap.zero_apply, map_zero, map_zero]

end LinearMap
