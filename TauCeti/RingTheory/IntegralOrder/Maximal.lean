/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Invertible
public import TauCeti.Algebra.MonoidAlgebra.Trace
public import TauCeti.RingTheory.IntegralOrder.Overorder
public import TauCeti.RepresentationTheory.GroupAlgebra.Average
import TauCeti.Algebra.Module.Lattice.Endomorphism
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Maximal orders

Let `R` be a domain with fraction field `F` and `E` a finite-dimensional `F`-algebra. An `R`-order
`Λ` in `E` is *maximal* if it is not properly contained in another `R`-order in `E`. Maximal orders
play, for noncommutative algebras, the role that rings of integers play for number fields.

In a commutative algebra every order consists of integral elements, so it lies in the integral
closure of `R`. Whenever that integral closure is itself an order, it is therefore the unique
maximal order. This applies to `R` itself inside `F` when `R` is integrally closed, and to the
integral closure of a noetherian N-1 domain `R` in an étale `F`-algebra, for instance a finite
separable field extension of `F`
(`TauCeti.IntegralOrder.isMaximalOrder_iff_eq_integralClosure_of_etale`).

In general an algebra has many maximal orders, and an order need not be maximal even when the
algebra is commutative. For a finite group `G` whose order is invertible in `F` but not in `R`,
the averaging idempotent `e = #G⁻¹ ∑ g` of `F[G]` is integral over `R` and absorbed by every group
element, so `R[G] + R e` is an order strictly containing `R[G]`; thus `R[G]` is not maximal. The
hypothesis on `#G` cannot be dropped: over `R = F = 𝔽_p` and `G = C_p` the group ring `R[G]` is the
only order in `F[G]`.

Maximal orders exist whenever `R` is integrally closed and noetherian and the regular trace form of
`E` is nondegenerate: every order then lies in a maximal one. All orders containing a given order
`Λ` lie in one finitely generated `R`-module, the trace-dual lattice of an `F`-basis of `E` inside
`Λ`, so they satisfy the ascending chain condition and have a maximal element; since any order
containing that element also contains `Λ`, it is a maximal order. The nondegeneracy holds for
`F[G]` when the order of the finite group `G` is nonzero in `F`, so `R[G]` then lies in a maximal
order of `F[G]`; in characteristic zero it holds for every semisimple algebra.

## Main definitions

* `TauCeti.IntegralOrder.IsMaximalOrder F Λ`: the `R`-order `Λ` in `E` is maximal among `R`-orders.

## Main results

* `TauCeti.IntegralOrder.IsMaximalOrder.mem_iff_forall_smul_mem`: a maximal order of a `K`-algebra
  `E` preserving a full lattice of a faithful `E`-module, on which `K` acts through `E`, is the
  stabilizer of that lattice.
* `TauCeti.IntegralOrder.isMaximalOrder_map_iff`: an isomorphism of `F`-algebras carries maximal
  orders to maximal orders.
* `TauCeti.IntegralOrder.natCard_isMaximalOrder_and_map_le`: an isomorphism of `F`-algebras
  preserves the number of maximal orders containing a given subalgebra.
* `TauCeti.IntegralOrder.isMaximalOrder_iff_eq_integralClosure`: in a commutative algebra in which
  the integral closure of `R` is an order, the integral closure is the unique maximal order.
* `TauCeti.IntegralOrder.IsMaximalOrder.mem_of_isIntegral`: in a commutative algebra, a maximal
  order contains every integral element.
* `TauCeti.IntegralOrder.isMaximalOrder_bot`: an integrally closed domain is a maximal order in its
  fraction field.
* `TauCeti.IntegralOrder.IsOrder.exists_le_isMaximalOrder`: over an integrally closed noetherian
  domain, if the regular trace form of `E` is nondegenerate, every order lies in a maximal order.
* `TauCeti.IntegralOrder.groupRing_exists_le_isMaximalOrder`: if `#G` is nonzero in `F`, the group
  ring `R[G]` of a finite group lies in a maximal order of `F[G]`.
* `TauCeti.IntegralOrder.groupRing_not_isMaximalOrder`: if `#G` is invertible in `F` but not a unit
  of `R`, the group ring `R[G]` is not a maximal order in `F[G]`.
* `TauCeti.IntegralOrder.zsmul_average_mem_groupRingSubalgebra_iff`: an integer multiple `k e` of
  the averaging idempotent of `ℚ[G]` lies in `ℤ[G]` exactly when `#G ∣ k`.

## References

* H. Johnston, *Notes on Galois modules*, Definition 13.6 and Examples 13.7.
* J. Voight, *Quaternion algebras*, Definition 10.4.1 and paragraph 10.4.2; the existence of
  maximal orders is proved there for separable algebras with the reduced trace, and here with the
  regular trace.
-/

public section

open Module Submodule MonoidAlgebra

namespace TauCeti.IntegralOrder

section Basic

variable {R : Type*} (F : Type*) {E : Type*} [CommRing R] [CommRing F] [Ring E]
  [Algebra F E] [Algebra R E]

/-- An `R`-subalgebra `Λ` of an `F`-algebra `E` is a maximal `R`-order in `E` if it is an `R`-order
in `E` and is not properly contained in another `R`-order in `E`. The definition is exposed, so the
API of `Maximal` applies to it directly, e.g. `h.eq_of_le` and `h.not_gt` for `Maximal.eq_of_le` and
`Maximal.not_gt`. -/
@[expose] def IsMaximalOrder (Λ : Subalgebra R E) : Prop :=
  Maximal (IsOrder F) Λ

variable {F} {Λ : Subalgebra R E}

/-- A maximal order is a maximal element among the orders (this is the definition of
`IsMaximalOrder`). -/
theorem isMaximalOrder_iff_maximal : IsMaximalOrder F Λ ↔ Maximal (IsOrder F) Λ :=
  Iff.rfl

namespace IsMaximalOrder

/-- A maximal order is an order. -/
theorem isOrder (h : IsMaximalOrder F Λ) : IsOrder F Λ :=
  h.prop

/-- **A maximal order is the stabilizer of a lattice.** Let `K` be an `R`-algebra and let
`E` be a `K`-algebra acting faithfully on a module `V`, on which `K` acts through `E`. A maximal
`R`-order `Λ` in `E` which preserves a full lattice `L` of `V` consists of all elements of `E` which
preserve `L`. -/
theorem mem_iff_forall_smul_mem {R K E V : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [Ring E] [Algebra K E] [Algebra R E] [AddCommGroup V] [Module R V] [Module K V]
    [IsScalarTower R K V] [Module E V] [IsScalarTower R E V] [IsScalarTower K E V]
    [FaithfulSMul E V]
    {Λ : Subalgebra R E} (h : IsMaximalOrder K Λ) (L : Submodule R V) [L.IsFullLattice K]
    (hL : ∀ a ∈ Λ, ∀ v ∈ L, a • v ∈ L) {b : E} : b ∈ Λ ↔ ∀ v ∈ L, b • v ∈ L := by
  refine ⟨hL b, fun hb ↦ ?_⟩
  have : SMulCommClass E K V := IsScalarTower.to_smulCommClass'
  -- The algebra generated by `Λ` and `b` is an order, so it is `Λ`.
  obtain ⟨g, hg⟩ := (Module.Finite.iff_fg (N := Subalgebra.toSubmodule Λ)).1 h.isOrder.finite
  have : Module.Finite R (Algebra.adjoin R (insert b (g : Set E))) :=
    Algebra.finite_adjoin_of_finite_of_smul_mem (K := K) L (g.finite_toSet.insert b)
      (Set.forall_mem_insert.2 ⟨hb, fun a ha ↦
        hL a ((Subalgebra.mem_toSubmodule _).1 (hg ▸ Submodule.subset_span ha))⟩)
  have hle : Λ ≤ Algebra.adjoin R (insert b (g : Set E)) := by
    rw [← OrderEmbedding.le_iff_le Subalgebra.toSubmodule, ← hg, Submodule.span_le]
    exact (Set.subset_insert _ _).trans Algebra.subset_adjoin
  exact h.2 (h.isOrder.of_le hle) hle (Algebra.subset_adjoin (Set.mem_insert _ _))

end IsMaximalOrder

/-- **Maximal orders are transported by isomorphisms.** For an isomorphism `e : E ≃ₐ[F] E'` of
`F`-algebras, the image of `Λ` under `e` is a maximal `R`-order in `E'` exactly when `Λ` is a
maximal `R`-order in `E`. Conjugation by an invertible element of `E` is the main example. -/
theorem isMaximalOrder_map_iff [Algebra R F] [IsScalarTower R F E] {E' : Type*} [Ring E']
    [Algebra F E'] [Algebra R E'] [IsScalarTower R F E'] (e : E ≃ₐ[F] E') :
    IsMaximalOrder F (Λ.map (e.restrictScalars R : E →ₐ[R] E')) ↔ IsMaximalOrder F Λ := by
  refine ⟨fun h => ⟨(isOrder_map_iff e).1 h.isOrder, fun Γ hΓ hle x hx => ?_⟩,
    fun h => ⟨(isOrder_map_iff e).2 h.isOrder, fun Γ hΓ hle x hx => ?_⟩⟩
  · -- `e x` lies in the image of `Γ`, an order containing the image of `Λ`
    obtain ⟨y, hy, hyx⟩ := h.2 ((isOrder_map_iff e).2 hΓ) (Subalgebra.map_mono hle)
      (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩)
    rwa [← e.injective hyx]
  · -- the image of `Γ` under `e.symm` is an order containing `Λ`
    have hΛ : Λ ≤ Γ.map (e.symm.restrictScalars R : E' →ₐ[R] E) := fun y hy =>
      Subalgebra.mem_map.2 ⟨e y, hle (Subalgebra.mem_map.2 ⟨y, hy, rfl⟩), e.symm_apply_apply y⟩
    exact Subalgebra.mem_map.2 ⟨e.symm x, h.2 ((isOrder_map_iff e.symm).2 hΓ) hΛ
      (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩), e.apply_symm_apply x⟩
/-- **Maximal orders above an order are transported by isomorphisms.** An isomorphism
`e : E ≃ₐ[F] E'` of `F`-algebras matches the maximal `R`-orders of `E` containing `Λ` with the
maximal `R`-orders of `E'` containing `e(Λ)`, so there are equally many of them. -/
theorem natCard_isMaximalOrder_and_map_le [Algebra R F] [IsScalarTower R F E] {E' : Type*}
    [Ring E'] [Algebra F E'] [Algebra R E'] [IsScalarTower R F E'] (e : E ≃ₐ[F] E') :
    Nat.card {Γ : Subalgebra R E' //
        IsMaximalOrder F Γ ∧ Λ.map (e.restrictScalars R : E →ₐ[R] E') ≤ Γ} =
      Nat.card {Γ : Subalgebra R E // IsMaximalOrder F Γ ∧ Λ ≤ Γ} := by
  have hmap (Γ : Subalgebra R E) : Λ.map (e.restrictScalars R : E →ₐ[R] E') ≤
      Γ.map (e.restrictScalars R : E →ₐ[R] E') ↔ Λ ≤ Γ :=
    ⟨fun h x hx => by
      obtain ⟨y, hy, hyx⟩ := h (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩)
      rwa [← e.injective hyx], Subalgebra.map_mono⟩
  refine (Nat.card_congr (Equiv.subtypeEquiv
    { toFun := fun Γ => Γ.map (e.restrictScalars R : E →ₐ[R] E')
      invFun := fun Γ => Γ.map (e.symm.restrictScalars R : E' →ₐ[R] E)
      left_inv := fun Γ => SetLike.ext fun x => by simp [Subalgebra.mem_map]
      right_inv := fun Γ => SetLike.ext fun x => by simp [Subalgebra.mem_map] }
    fun Γ => ?_)).symm
  rw [Equiv.coe_fn_mk, isMaximalOrder_map_iff, hmap]

end Basic

section Commutative

variable {R F E : Type*} [CommRing R] [CommRing F] [CommRing E]
  [Algebra F E] [Algebra R E]

/-- **Uniqueness of the maximal order of a commutative algebra.** If the integral closure of `R` in
a commutative `F`-algebra `E` is an `R`-order, then it is the unique maximal `R`-order in `E`. -/
theorem isMaximalOrder_iff_eq_integralClosure (h : IsOrder F (integralClosure R E))
    {Λ : Subalgebra R E} : IsMaximalOrder F Λ ↔ Λ = integralClosure R E :=
  maximal_iff_eq h fun _ hΓ => hΓ.le_integralClosure

/-- If the integral closure of `R` in a commutative `F`-algebra `E` is an `R`-order, then it is a
maximal `R`-order. -/
theorem isMaximalOrder_integralClosure_of_isOrder (h : IsOrder F (integralClosure R E)) :
    IsMaximalOrder F (integralClosure R E) :=
  (isMaximalOrder_iff_eq_integralClosure h).2 rfl

/-- **A maximal order contains every integral element.** In a commutative algebra, if `x` is
integral over `R` then the `R`-algebra generated by a maximal order `Λ` and `x` is again an order,
so it is `Λ`. -/
theorem IsMaximalOrder.mem_of_isIntegral {Λ : Subalgebra R E} (h : IsMaximalOrder F Λ) {x : E}
    (hx : IsIntegral R x) : x ∈ Λ := by
  have : Module.Finite R Λ := h.isOrder.finite
  have : Module.Finite Λ (Algebra.adjoin Λ {x}) := .of_fg hx.tower_top.fg_adjoin_singleton
  have : Module.Finite R ((Algebra.adjoin Λ {x}).restrictScalars R) :=
    Module.Finite.trans (R := R) Λ (Algebra.adjoin Λ {x})
  have hle : Λ ≤ (Algebra.adjoin Λ {x}).restrictScalars R := fun y hy ↦ by
    have := Subalgebra.algebraMap_mem (Algebra.adjoin Λ {x}) (⟨y, hy⟩ : Λ)
    rwa [Subalgebra.algebraMap_apply, ← Subalgebra.mem_restrictScalars R] at this
  exact h.2 (h.isOrder.of_le hle) hle (Algebra.self_mem_adjoin_singleton Λ x)

end Commutative

section Field

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F] [IsFractionRing R F]

/-- An integrally closed domain `R` is a maximal `R`-order in its fraction field. -/
theorem isMaximalOrder_bot [IsIntegrallyClosed R] : IsMaximalOrder F (⊥ : Subalgebra R F) := by
  rw [← IsIntegrallyClosed.integralClosure_eq_bot R F]
  refine isMaximalOrder_integralClosure_of_isOrder ?_
  rw [IsIntegrallyClosed.integralClosure_eq_bot]
  exact isOrder_bot

end Field

section Existence

variable {R F E : Type*} [CommRing R] [Field F] [Ring E]
  [Algebra R F] [IsFractionRing R F] [Algebra F E] [Algebra R E] [IsScalarTower R F E]
  [IsIntegrallyClosed R] [IsNoetherianRing R]

/-- **Every order lies in a maximal order.** Let `R` be an integrally closed noetherian domain with
fraction field `F` and `E` an `F`-algebra whose regular trace form
`(x, y) ↦ Tr_F (x * y)` is nondegenerate. Every `R`-order in `E` is contained in a maximal `R`-order
in `E`. The algebra `E` is finite-dimensional because it has an order
(`TauCeti.IntegralOrder.IsOrder.finiteDimensional`), so in characteristic zero
`TauCeti.nondegenerate_regularTraceForm` supplies the nondegeneracy when `E` is semisimple. -/
theorem IsOrder.exists_le_isMaximalOrder (hB : (Algebra.regularTraceForm F E).Nondegenerate)
    {Λ : Subalgebra R E} (hΛ : IsOrder F Λ) : ∃ Γ, Λ ≤ Γ ∧ IsMaximalOrder F Γ := by
  -- a maximal order among the orders containing `Λ` is a maximal order
  have := wellFoundedGT_isOrder (R := R) hB
  obtain ⟨Γ, hle, hmax⟩ := exists_maximal_ge_of_wellFoundedGT
    (fun _ : {Γ : Subalgebra R E // IsOrder F Γ} => True) ⟨Λ, hΛ⟩ trivial
  exact ⟨Γ.val, hle, maximal_true_subtype.mp hmax⟩

omit [Ring E] [Algebra F E] [Algebra R E] [IsScalarTower R F E] in
variable (R F) in
/-- **Group rings lie in maximal orders.** Let `R` be an integrally closed noetherian domain with
fraction field `F`, and `G` a group such that `Nat.card G` is nonzero in `F`; in particular `G` is
finite. Then the group ring `R[G]` is contained in a maximal `R`-order in `F[G]`. For
finite `G`, for example, `ℤ[G]` lies in a maximal order of `ℚ[G]`. -/
theorem groupRing_exists_le_isMaximalOrder (G : Type*) [Group G] [NeZero (Nat.card G : F)] :
    ∃ Γ, groupRingSubalgebra R F G ≤ Γ ∧ IsMaximalOrder F Γ :=
  have : Finite G := finite_of_natCast_card_ne_zero (NeZero.ne (Nat.card G : F))
  (groupRing_isOrder R F G).exists_le_isMaximalOrder MonoidAlgebra.nondegenerate_regularTraceForm

end Existence

section GroupRing

variable {R F G : Type*} [CommRing R] [CommRing F] [Algebra R F] [Group G]

/-- **Group rings are not maximal orders.** Let `G` be a finite group whose order is invertible in
`F` but is not a unit of `R`, where `R → F` is injective. Then the group ring `R[G]` is not a
maximal `R`-order in `F[G]`: adjoining the averaging idempotent `#G⁻¹ ∑ g` gives a strictly
larger order. -/
theorem groupRing_not_isMaximalOrder [Fintype G] [FaithfulSMul R F]
    [Invertible (Fintype.card G : F)] (hG : ¬IsUnit (Fintype.card G : R)) :
    ¬IsMaximalOrder F (groupRingSubalgebra R F G) := by
  classical
  set e := GroupAlgebra.average F G
  -- the group elements together with `e` form a finite multiplicatively closed set
  set S : Set (MonoidAlgebra F G) := insert e (Set.range fun g : G => single g (1 : F))
  have hS : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := by
    rintro x (rfl | ⟨g, rfl⟩) y (rfl | ⟨h, rfl⟩)
    · exact .inl (GroupAlgebra.isIdempotentElem_average F G).eq
    · exact .inl (GroupAlgebra.mul_average_right F G h)
    · exact .inl (GroupAlgebra.mul_average_left F G g)
    · exact .inr ⟨g * h, by simp [single_mul_single]⟩
  -- so the `R`-subalgebra it generates is its `R`-span `R[G] + R e`
  let Γ := Algebra.adjoin R S
  have hΓ : Subalgebra.toSubmodule Γ = span R S :=
    Algebra.adjoin_eq_span_of_subset R fun _ hx => subset_span <|
      Submonoid.closure_induction (fun _ h => h) (.inr ⟨1, one_def.symm⟩)
        (fun _ _ _ _ ha hb => hS _ ha _ hb) hx
  have : Module.Finite R Γ :=
    Module.Finite.iff_fg.2 <| hΓ ▸ fg_span ((Set.finite_range _).insert e)
  have hle : groupRingSubalgebra R F G ≤ Γ := fun x hx => by
    rw [← Subalgebra.mem_toSubmodule, toSubmodule_groupRingSubalgebra] at hx
    rw [← Subalgebra.mem_toSubmodule, hΓ]
    exact span_mono (Set.subset_insert _ _) hx
  -- `e ∉ R[G]`: its coefficients are `#G⁻¹`, which would otherwise make `#G` a unit of `R`
  have he : e ∉ groupRingSubalgebra R F G := fun he => by
    obtain ⟨r, hr⟩ := mem_groupRingSubalgebra.1 he 1
    refine hG (IsUnit.of_mul_eq_one r (FaithfulSMul.algebraMap_injective R F ?_))
    rw [GroupAlgebra.coeff_average] at hr
    simp [hr]
  exact fun h => Maximal.not_gt h ((groupRing_isOrder R F G).of_le hle)
    (lt_of_le_of_ne hle fun h => he (h ▸ Algebra.subset_adjoin (Set.mem_insert e _)))

/-- In `ℚ[G]`, an integer multiple `k e₁` of the averaging idempotent `e₁ = #G⁻¹ ∑_g g` lies in
the group ring `ℤ[G]` exactly when `#G` divides `k`. -/
theorem zsmul_average_mem_groupRingSubalgebra_iff [Fintype G] {k : ℤ} :
    k • GroupAlgebra.average ℚ G ∈ groupRingSubalgebra ℤ ℚ G ↔ (Fintype.card G : ℤ) ∣ k := by
  have hG : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hcoeff (g : G) : (k • GroupAlgebra.average ℚ G).coeff g = k * (Fintype.card G : ℚ)⁻¹ := by
    rw [← Int.cast_smul_eq_zsmul ℚ, MonoidAlgebra.coeff_smul_apply,
      GroupAlgebra.coeff_average, smul_eq_mul, invOf_eq_inv]
  simp only [mem_groupRingSubalgebra, hcoeff, RingHom.mem_range, eq_intCast, forall_const]
  refine ⟨fun ⟨m, hm⟩ => ⟨m, ?_⟩, fun ⟨m, hm⟩ => ⟨m, ?_⟩⟩
  · rw [eq_mul_inv_iff_mul_eq₀ hG] at hm
    exact_mod_cast hm.symm.trans (mul_comm _ _)
  · rw [hm, Int.cast_mul, Int.cast_natCast, mul_comm, inv_mul_cancel_left₀ hG]

/-- `ℤ[G]` is not a maximal order in `ℚ[G]` for a nontrivial group `G`. For infinite `G` it is not
an order, as it is not finitely generated over `ℤ`. -/
theorem groupRing_int_not_isMaximalOrder [Nontrivial G] :
    ¬IsMaximalOrder ℚ (groupRingSubalgebra ℤ ℚ G) := by
  intro hmax
  have := hmax.isOrder.finiteDimensional
  have : Fintype G := FiniteDimensional.fintypeBasisIndex (MonoidAlgebra.basis G ℚ)
  have : Invertible (Fintype.card G : ℚ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  refine groupRing_not_isMaximalOrder (fun h => ?_) hmax
  have := Fintype.one_lt_card (α := G)
  rcases Int.isUnit_iff.1 h with h | h <;> omega

end GroupRing

end TauCeti.IntegralOrder
