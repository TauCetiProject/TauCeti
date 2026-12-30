/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import TauCeti.RingTheory.Kaehler.MapSemilinear

/-!
# Relations between differentials at a finitely generated stage

Let `A` be a commutative algebra over a ring `R`. The module of differentials `Ω[A⁄R]` is generated
by the symbols `dx` subject to additivity, the Leibniz rule and `dr = 0` for `r ∈ R`. A linear
relation between differentials in `Ω[A⁄R]` follows from finitely many of these, and so it already
holds in `Ω[S⁄R]` for a finitely generated subalgebra `S`. We state this for relations that express
`dx` through the `dt` with `t` in a given set `T`. For a field extension `F / K` the relation then
holds over a finitely generated subextension.

## Main results

* `TauCeti.KaehlerDifferential.D_mem_span_of_mapsTo`: such a relation persists along algebra
  homomorphisms.
* `TauCeti.KaehlerDifferential.exists_subalgebra_fg_D_mem_span`: if `dx` lies in the span of the
  `dt` with `t ∈ T` over `A`, then it does so over some finitely generated subalgebra.
* `TauCeti.KaehlerDifferential.exists_subalgebra_fg_forall_D_mem_span`: the same for finitely many
  `x` at once.
* `TauCeti.KaehlerDifferential.exists_fg_forall_D_mem_span`: the same over a finitely generated
  subextension of a field extension.
-/

public section

open KaehlerDifferential

open scoped IntermediateField.algebraAdjoinAdjoin

namespace TauCeti.KaehlerDifferential

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- Let `f : A → B` be a homomorphism of `R`-algebras that maps `T` into `T'`. If `dx` lies in the
span of the `dt` with `t ∈ T`, then `d(f x)` lies in the span of the `dt` with `t ∈ T'`. -/
theorem D_mem_span_of_mapsTo (f : A →ₐ[R] B) {T : Set A} {T' : Set B} (hT : Set.MapsTo f T T')
    {x : A} (hx : D R A x ∈ Submodule.span A (D R A '' T)) :
    D R B (f x) ∈ Submodule.span B (D R B '' T') := by
  have hle : Submodule.span A (D R A '' T) ≤
      (Submodule.span B (D R B '' T')).comap (mapSemilinear f) := by
    rw [Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, mapSemilinear_D]
    exact Submodule.subset_span ⟨f t, hT ht, rfl⟩
  have h := hle hx
  rwa [Submodule.mem_comap, mapSemilinear_D] at h

/-- The map of free modules on differentials induced by a ring homomorphism. -/
private noncomputable def freeMap (f : A →+* B) : (A →₀ A) →+ (B →₀ B) :=
  (Finsupp.mapDomain.addMonoidHom f).comp (Finsupp.mapRange.addMonoidHom (f : A →+ B))

private theorem freeMap_single (f : A →+* B) (a b : A) :
    freeMap f (Finsupp.single a b) = Finsupp.single (f a) (f b) := by
  simp [freeMap]

private theorem freeMap_smul (f : A →+* B) (c : A) (z : A →₀ A) :
    freeMap f (c • z) = f c • freeMap f z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => rw [smul_add, map_add, hz, hw, map_add, smul_add]
  | single a b => simp [freeMap_single]

private theorem freeMap_apply {f : A →+* B} (hf : Function.Injective f) (z : A →₀ A) (a : A) :
    freeMap f z (f a) = f (z a) := by
  simp [freeMap, Finsupp.mapDomain_apply_of_injective hf]

private theorem linearCombination_freeMap (f : A →ₐ[R] B) (z : A →₀ A) :
    Finsupp.linearCombination B (D R B) (freeMap (f : A →+* B) z) =
      mapSemilinear f (Finsupp.linearCombination A (D R A) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]
  | single a b =>
    rw [freeMap_single, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      mapSemilinear_smul, mapSemilinear_D, RingHom.coe_coe]

private theorem freeMap_val_freeMap_inclusion {S S' : Subalgebra R A} (h : S ≤ S') (z : S →₀ S) :
    freeMap (S'.val : S' →+* A) (freeMap (Subalgebra.inclusion h : S →+* S') z) =
      freeMap (S.val : S →+* A) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | single a b => simp [freeMap_single]

/-- A relation between differentials over `A` comes from a relation over a finitely generated
subalgebra. -/
private theorem exists_fg_freeMap_eq {z : A →₀ A} (hz : Finsupp.linearCombination A (D R A) z = 0) :
    ∃ S : Subalgebra R A, S.FG ∧ ∃ w : S →₀ S,
      Finsupp.linearCombination S (D R S) w = 0 ∧ freeMap (S.val : S →+* A) w = z := by
  have hfg (x y : A) : (Algebra.adjoin R {x, y}).FG :=
    Subalgebra.fg_def.2 ⟨_, Set.toFinite _, rfl⟩
  replace hz : z ∈ KaehlerDifferential.kerTotal R A := by
    rwa [← KaehlerDifferential.kerTotal_eq, LinearMap.mem_ker]
  rw [KaehlerDifferential.kerTotal] at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain (⟨⟨x, y⟩, rfl⟩ | ⟨⟨x, y⟩, rfl⟩) | ⟨r, rfl⟩ := hz
    · let x' : Algebra.adjoin R {x, y} := ⟨x, Algebra.subset_adjoin (by simp)⟩
      let y' : Algebra.adjoin R {x, y} := ⟨y, Algebra.subset_adjoin (by simp)⟩
      exact ⟨_, hfg x y, .single x' 1 + .single y' 1 - .single (x' + y') 1, by simp, by
        simp [freeMap_single, x', y']⟩
    · let x' : Algebra.adjoin R {x, y} := ⟨x, Algebra.subset_adjoin (by simp)⟩
      let y' : Algebra.adjoin R {x, y} := ⟨y, Algebra.subset_adjoin (by simp)⟩
      exact ⟨_, hfg x y, .single y' x' + .single x' y' - .single (x' * y') 1, by simp, by
        simp [freeMap_single, x', y']⟩
    · exact ⟨⊥, Subalgebra.fg_bot, .single (algebraMap R _ r) 1, by simp, by
        simp [freeMap_single]⟩
  | zero => exact ⟨⊥, Subalgebra.fg_bot, 0, by simp, by simp⟩
  | add z z' _ _ hz hz' =>
    obtain ⟨S, hS, w, hw, rfl⟩ := hz
    obtain ⟨S', hS', w', hw', rfl⟩ := hz'
    refine ⟨S ⊔ S', hS.sup hS', freeMap (Subalgebra.inclusion (le_sup_left : S ≤ S ⊔ S')) w +
      freeMap (Subalgebra.inclusion (le_sup_right : S' ≤ S ⊔ S')) w', ?_, ?_⟩
    · rw [map_add, linearCombination_freeMap, linearCombination_freeMap, hw, hw', map_zero,
        map_zero, add_zero]
    · rw [map_add, freeMap_val_freeMap_inclusion, freeMap_val_freeMap_inclusion]
  | smul c z _ hz =>
    obtain ⟨S, hS, w, hw, rfl⟩ := hz
    let c' : ↥(S ⊔ Algebra.adjoin R {c}) :=
      ⟨c, le_sup_right (a := S) (Algebra.self_mem_adjoin_singleton R c)⟩
    refine ⟨S ⊔ Algebra.adjoin R {c}, hS.sup (Subalgebra.fg_def.2 ⟨_, Set.finite_singleton c, rfl⟩),
      c' • freeMap (Subalgebra.inclusion (le_sup_left : S ≤ S ⊔ Algebra.adjoin R {c})) w, ?_, ?_⟩
    · rw [map_smul, linearCombination_freeMap, hw, map_zero, smul_zero]
    · rw [freeMap_smul, freeMap_val_freeMap_inclusion, RingHom.coe_coe, Subalgebra.val_apply]

/-- If `dx` lies in the span of the `dt` with `t ∈ T` over `A`, then it does so over some finitely
generated subalgebra of `A`. -/
theorem exists_subalgebra_fg_D_mem_span {T : Set A} {x : A}
    (hx : D R A x ∈ Submodule.span A (D R A '' T)) :
    ∃ S : Subalgebra R A, S.FG ∧ ∃ h : x ∈ S,
      D R S ⟨x, h⟩ ∈ Submodule.span S (D R S '' (Subtype.val ⁻¹' T)) := by
  obtain ⟨l, hl, hlx⟩ := (Finsupp.mem_span_image_iff_linearCombination A).1 hx
  obtain ⟨S, hS, w, hw, hwl⟩ := exists_fg_freeMap_eq (R := R) (z := .single x 1 - l) (by
    rw [map_sub, hlx, Finsupp.linearCombination_single, one_smul, sub_self])
  let S' := S ⊔ Algebra.adjoin R {x}
  let x' : S' := ⟨x, le_sup_right (a := S) (Algebra.self_mem_adjoin_singleton R x)⟩
  refine ⟨S', hS.sup (Subalgebra.fg_def.2 ⟨_, Set.finite_singleton x, rfl⟩), x'.property, ?_⟩
  -- The relation `dx = ∑ c_t dt` over `A` is the image of a relation over `S[x]`.
  let l' := Finsupp.single x' 1 - freeMap (Subalgebra.inclusion (le_sup_left : S ≤ S')) w
  have hl' : freeMap (S'.val : S' →+* A) l' = l := by
    rw [map_sub, freeMap_val_freeMap_inclusion, hwl, freeMap_single, map_one, RingHom.coe_coe,
      Subalgebra.val_apply]
    exact sub_sub_cancel _ _
  refine (Finsupp.mem_span_image_iff_linearCombination _).2 ⟨l', fun a ha ↦ ?_, ?_⟩
  · refine hl (Finsupp.mem_support_iff.2 ?_)
    rw [← hl']
    exact (freeMap_apply (f := (S'.val : S' →+* A)) Subtype.val_injective l' a).trans_ne
      (by simpa using ha)
  · rw [map_sub, linearCombination_freeMap, hw, map_zero, sub_zero,
      Finsupp.linearCombination_single, one_smul]

/-- The case of `TauCeti.KaehlerDifferential.D_mem_span_of_mapsTo` for the inclusion of a subalgebra
into a larger one. -/
private theorem D_mem_span_of_le {S S' : Subalgebra R A} (h : S ≤ S') {T : Set A} {x : A}
    (hx : x ∈ S) (hD : D R S ⟨x, hx⟩ ∈ Submodule.span S (D R S '' (Subtype.val ⁻¹' T))) :
    D R S' ⟨x, h hx⟩ ∈ Submodule.span S' (D R S' '' (Subtype.val ⁻¹' T)) := by
  have hT : Set.MapsTo (Subalgebra.inclusion h) (Subtype.val ⁻¹' T) (Subtype.val ⁻¹' T) :=
    fun t ht ↦ by rwa [Set.mem_preimage, Subalgebra.coe_inclusion]
  exact Subalgebra.inclusion_mk h x hx ▸ D_mem_span_of_mapsTo _ hT hD

/-- If the `dx` with `x` in a finite set `X` lie in the span of the `dt` with `t ∈ T` over `A`, then
they all do so over some finitely generated subalgebra of `A`. -/
theorem exists_subalgebra_fg_forall_D_mem_span {X T : Set A} (hX : X.Finite)
    (h : ∀ x ∈ X, D R A x ∈ Submodule.span A (D R A '' T)) :
    ∃ S : Subalgebra R A, S.FG ∧ ∀ x ∈ X, ∃ h : x ∈ S,
      D R S ⟨x, h⟩ ∈ Submodule.span S (D R S '' (Subtype.val ⁻¹' T)) := by
  induction X, hX using Set.Finite.induction_on with
  | empty => exact ⟨⊥, Subalgebra.fg_bot, by simp⟩
  | @insert a X _ _ ih =>
    obtain ⟨S, hS, hSX⟩ := ih fun x hx ↦ h x (Set.mem_insert_of_mem a hx)
    obtain ⟨S', hS', ha, haT⟩ := exists_subalgebra_fg_D_mem_span (h a (Set.mem_insert a X))
    refine ⟨S ⊔ S', hS.sup hS', fun x hx ↦ ?_⟩
    rcases Set.mem_insert_iff.1 hx with rfl | hx
    · exact ⟨_, D_mem_span_of_le le_sup_right ha haT⟩
    · obtain ⟨hxS, hxT⟩ := hSX x hx
      exact ⟨_, D_mem_span_of_le le_sup_left hxS hxT⟩

/-- Let `F / K` be a field extension. If the `dx` with `x` in a finite set `X` lie in the span of
the `dt` with `t ∈ T` over `F`, then they all do so over some finitely generated subextension. -/
theorem exists_fg_forall_D_mem_span {K F : Type*} [Field K] [Field F] [Algebra K F] {X T : Set F}
    (hX : X.Finite) (h : ∀ x ∈ X, D K F x ∈ Submodule.span F (D K F '' T)) :
    ∃ E : IntermediateField K F, E.FG ∧ ∀ x ∈ X, ∃ h : x ∈ E,
      D K E ⟨x, h⟩ ∈ Submodule.span E (D K E '' (Subtype.val ⁻¹' T)) := by
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := exists_subalgebra_fg_forall_D_mem_span hX h
  refine ⟨.adjoin K s, IntermediateField.fg_adjoin_finset s, fun x hx ↦ ?_⟩
  obtain ⟨hxS, hxT⟩ := hs x hx
  let f := IsScalarTower.toAlgHom K (Algebra.adjoin K (s : Set F))
    (IntermediateField.adjoin K (s : Set F))
  have hf (y) : (f y : F) = y := IntermediateField.algebraAdjoinAdjoin.coe_algebraMap K _ y
  have hT : Set.MapsTo f (Subtype.val ⁻¹' T) (Subtype.val ⁻¹' T) :=
    fun t ht ↦ by rwa [Set.mem_preimage, hf]
  have hx' := IntermediateField.algebra_adjoin_le_adjoin K _ hxS
  have hfx : f ⟨x, hxS⟩ = ⟨x, hx'⟩ := Subtype.ext (hf _)
  exact ⟨hx', hfx ▸ D_mem_span_of_mapsTo f hT hxT⟩

end TauCeti.KaehlerDifferential
