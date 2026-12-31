/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.ConjAct
public import TauCeti.Algebra.Module.LocalizedModule.Submodule
public import TauCeti.Algebra.Ring.Subgroup
public import TauCeti.RingTheory.IntegralOrder.Basic

/-!
# The left order of a lattice

Let `R` be a commutative ring and `E` an `R`-algebra, not necessarily commutative. The left order of
an `R`-submodule `M` of `E` is the `R`-subalgebra `O_l(M) = {x ∈ E | x * M ⊆ M}`, the largest
subalgebra of `E` over which `M` is a left module. When `R` is a noetherian ring with fraction field
`F`, `E` is an `F`-algebra and `M` is an `R`-lattice in `E`, the left order is an `R`-order in `E`.
This is the standard way of producing orders from lattices: for instance the associated order of a
Galois extension is the left order of the lattice corresponding to its ring of integers.

The lattice statement rests on clearing denominators, `Submodule.FG.exists_smul_mem_of_le_span` in
`TauCeti.Algebra.Module.LocalizedModule.Submodule`, the uniform version of Mathlib's
`multiple_mem_span_of_mem_localization_span`.

## Main definitions

* `Submodule.leftOrder M`: the left order `{x ∈ E | x * M ⊆ M}` of an `R`-submodule `M` of `E`.
* `Submodule.leftOrderIdeal M`: the left ideal `M ∩ O_l(M)` of the left order (equal to `M` when
  `M ⊆ O_l(M)`).
* `Submodule.instModuleLeftOrder`, `NonUnitalSubalgebra.instModuleLeftOrder`: the action of `O_l(M)`
  on `M` by left multiplication, for a submodule and for a nonunital subalgebra.

## Main results

* `Submodule.mem_leftOrder_iff`: `x ∈ O_l(M)` exactly when `x * m ∈ M` for all `m ∈ M`.
* `Submodule.mem_leftOrder_span_iff`: `x ∈ O_l(span R s)` exactly when `x * y ∈ span R s` for all
  `y ∈ s`.
* `Submodule.le_leftOrder_iff`: `O_l(M)` is the largest subalgebra `Λ` with `Λ * M ≤ M`.
* `Subalgebra.leftOrder_toSubmodule`: the left order of a subalgebra, and in particular of an order,
  is itself.
* `Submodule.leftOrder_smul`: rescaling `M` by a central left-regular element, for instance a
  nonzero element of a field, does not change its left order.
* `Submodule.leftOrder_le_leftOrder_mul`: `O_l(M) ⊆ O_l(M N)`.
* `Submodule.leftOrder_mul_span_singleton` and `Submodule.leftOrder_span_singleton_mul`:
  `O_l(M u) = O_l(M)` and `O_l(u M) = u O_l(M) u⁻¹` for a unit `u`, the latter also in membership
  form `Submodule.mem_leftOrder_span_singleton_mul_iff`.
* `Submodule.leftOrder_map`: an isomorphism of algebras carries left orders to left orders.
* `Submodule.toSubring_leftOrder`: over a ring, the left order has the same underlying subring as
  the multiplier ring `AddSubgroup.multiplierRing` of `M`, so results about either apply to both.
* `Submodule.leftOrder_isOrder`: over a noetherian `R`, the left order of an `R`-lattice is an
  `R`-order.

## References

* H. Johnston, *Notes on Galois modules*, Definition 3.11 and Proposition 3.12.
* J. Voight, *Quaternion algebras*, Lemma 10.2.7.
-/

public section

open scoped Pointwise nonZeroDivisors

namespace Submodule

section Basic

variable {R E : Type*} [CommSemiring R] [Semiring E] [Algebra R E]

/-- The **left order** `O_l(M) = {x ∈ E | x * M ⊆ M}` of an `R`-submodule `M` of an `R`-algebra
`E`: the largest `R`-subalgebra of `E` over which `M` is a left module. -/
def leftOrder (M : Submodule R E) : Subalgebra R E where
  carrier := {x | ∀ m ∈ M, x * m ∈ M}
  mul_mem' {x y} hx hy m hm := by
    rw [mul_assoc]
    exact hx _ (hy m hm)
  add_mem' {x y} hx hy m hm := by
    rw [add_mul]
    exact add_mem (hx m hm) (hy m hm)
  algebraMap_mem' r m hm := by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact smul_mem _ r hm

variable {M : Submodule R E}

/-- An element lies in the left order of `M` exactly when left multiplication by it preserves
`M`. -/
@[simp]
theorem mem_leftOrder_iff {x : E} : x ∈ M.leftOrder ↔ ∀ m ∈ M, x * m ∈ M :=
  Iff.rfl

/-- The left order of `M` acts on `M` by left multiplication. -/
instance instModuleLeftOrder (M : Submodule R E) : Module M.leftOrder M where
  smul x m := ⟨x * m, mem_leftOrder_iff.1 x.property m m.property⟩
  one_smul m := Subtype.ext (one_mul (m : E))
  mul_smul x y m := Subtype.ext (mul_assoc (x : E) y m)
  smul_zero x := Subtype.ext (mul_zero (x : E))
  smul_add x m n := Subtype.ext (mul_add (x : E) m n)
  add_smul x y m := Subtype.ext (add_mul (x : E) y m)
  zero_smul m := Subtype.ext (zero_mul (m : E))

@[simp]
theorem coe_leftOrder_smul (x : M.leftOrder) (m : M) : ((x • m : M) : E) = x * m :=
  (rfl)

instance instIsScalarTowerLeftOrder (M : Submodule R E) : IsScalarTower R M.leftOrder M where
  smul_assoc r x m := Subtype.ext (smul_mul_assoc r (x : E) m)

section NonUnitalSubalgebra

variable (S : NonUnitalSubalgebra R E)

/-- The left order of a nonunital subalgebra `S` acts on `S` by left multiplication. -/
instance _root_.NonUnitalSubalgebra.instModuleLeftOrder : Module S.toSubmodule.leftOrder S :=
  inferInstanceAs (Module S.toSubmodule.leftOrder S.toSubmodule)

variable {S} in
@[simp]
theorem _root_.NonUnitalSubalgebra.coe_leftOrder_smul (x : S.toSubmodule.leftOrder) (y : S) :
    ((x • y : S) : E) = x * y :=
  (rfl)

instance _root_.NonUnitalSubalgebra.instIsScalarTowerLeftOrder :
    IsScalarTower R S.toSubmodule.leftOrder S :=
  inferInstanceAs (IsScalarTower R S.toSubmodule.leftOrder S.toSubmodule)

instance _root_.NonUnitalSubalgebra.instIsScalarTowerLeftOrderSelf :
    IsScalarTower S.toSubmodule.leftOrder S S where
  smul_assoc x y z := Subtype.ext (mul_assoc (x : E) y z)

end NonUnitalSubalgebra

/-- **Universal property of the left order.** A subalgebra `Λ` lies in the left order of `M` exactly
when `Λ * M ≤ M`, so `O_l(M)` is the largest subalgebra over which `M` is a left module. -/
theorem le_leftOrder_iff {Λ : Subalgebra R E} :
    Λ ≤ M.leftOrder ↔ Subalgebra.toSubmodule Λ * M ≤ M := by
  rw [mul_le]
  exact ⟨fun h x hx m hm => mem_leftOrder_iff.1 (h hx) m hm, fun h x hx => h x hx⟩

/-- **Rescaling does not change the left order.** For a central left-regular element `a` of `E`,
for instance a nonzero element when `E` is a field, `O_l(a • M) = O_l(M)`. -/
theorem leftOrder_smul (M : Submodule R E) {a : E} (ha : IsLeftRegular a)
    (hc : a ∈ Set.center E) : (a • M).leftOrder = M.leftOrder := by
  -- `x * (a * m) = a * (x * m)` by centrality, and `a * y ∈ a • M ↔ y ∈ M` by regularity
  have hcomm (x m : E) : x * (a * m) = a * (x * m) := by
    rw [← mul_assoc, Semigroup.mem_center_iff.1 hc x, mul_assoc]
  have hmem {y : E} : a * y ∈ a • M ↔ y ∈ M := by
    refine ⟨fun h => ?_, smul_mem_pointwise_smul y a M⟩
    obtain ⟨m, hm, hmy⟩ := mem_smul_pointwise_iff_exists _ _ _ |>.1 h
    rwa [← ha hmy]
  ext x
  simp only [mem_leftOrder_iff, mem_smul_pointwise_iff_exists, smul_eq_mul]
  refine ⟨fun h m hm => ?_, ?_⟩
  · rw [← hmem, ← hcomm]
    exact h _ ⟨m, hm, rfl⟩
  · rintro h _ ⟨m, hm, rfl⟩
    rw [hcomm]
    exact smul_mem_pointwise_smul _ a M (h m hm)

/-- The left order of `M` acts on `M` with image `M`: `O_l(M) M = M`. -/
@[simp]
theorem toSubmodule_leftOrder_mul_self (M : Submodule R E) :
    Subalgebra.toSubmodule M.leftOrder * M = M :=
  le_antisymm (le_leftOrder_iff.1 le_rfl) fun m hm => by
    simpa using mul_mem_mul ((Subalgebra.mem_toSubmodule _).2 M.leftOrder.one_mem) hm

/-- **Left orders of products.** `O_l(M) ⊆ O_l(M N)`. -/
theorem leftOrder_le_leftOrder_mul (M N : Submodule R E) : M.leftOrder ≤ (M * N).leftOrder := by
  rw [le_leftOrder_iff, ← mul_assoc]
  exact mul_le_mul' (le_leftOrder_iff.1 le_rfl) le_rfl

/-- Right multiplication by a unit `u` does not change the left order: `O_l(M u) = O_l(M)`. -/
@[simp]
theorem leftOrder_mul_span_singleton (M : Submodule R E) (u : Eˣ) :
    (M * span R {(u : E)}).leftOrder = M.leftOrder := by
  ext x
  simp only [mem_leftOrder_iff, mem_mul_span_singleton, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine ⟨fun h m hm => ?_, fun h m hm => ⟨x * m, h m hm, mul_assoc _ _ _⟩⟩
  obtain ⟨z, hz, hzu⟩ := h m hm
  rw [← mul_assoc, Units.mul_left_inj] at hzu
  exact hzu ▸ hz

/-- **Left orders are transported by algebra isomorphisms.** For an isomorphism `e` of
`R`-algebras, `O_l(e M) = e O_l(M)`. -/
@[simp]
theorem leftOrder_map {E' : Type*} [Semiring E'] [Algebra R E'] (M : Submodule R E)
    (e : E ≃ₐ[R] E') : (M.map e.toLinearMap).leftOrder = M.leftOrder.map (e : E →ₐ[R] E') := by
  ext x
  obtain ⟨x, rfl⟩ := e.surjective x
  simp [Subalgebra.mem_map, e.injective.eq_iff, e.surjective.forall, ← map_mul]

/-- **The left order of a span.** An element `x` lies in the left order of `span R s` exactly when
`x * y ∈ span R s` for every generator `y ∈ s`. -/
theorem mem_leftOrder_span_iff {s : Set E} {x : E} :
    x ∈ (span R s).leftOrder ↔ ∀ y ∈ s, x * y ∈ span R s := by
  refine ⟨fun h y hy => mem_leftOrder_iff.1 h y (subset_span hy), fun h => ?_⟩
  refine mem_leftOrder_iff.2 fun z hz => ?_
  induction hz using span_induction with
  | mem z hz => exact h z hz
  | zero => simp
  | add z w _ _ hz hw => simpa [mul_add] using add_mem hz hw
  | smul c z _ hz => simpa [mul_smul_comm] using smul_mem _ c hz

/-- **Left orders under left multiplication by a unit.** `O_l(u M) = u O_l(M) u⁻¹`: an element `x`
lies in `O_l(u M)` exactly when `u⁻¹ x u` lies in `O_l(M)`. -/
theorem mem_leftOrder_span_singleton_mul_iff (M : Submodule R E) (u : Eˣ) {x : E} :
    x ∈ (span R {(u : E)} * M).leftOrder ↔ ↑u⁻¹ * x * u ∈ M.leftOrder := by
  simp only [mem_leftOrder_iff, mem_span_singleton_mul, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine ⟨fun h m hm => ?_, fun h m hm => ⟨_, h m hm, ?_⟩⟩
  · obtain ⟨z, hz, hzu⟩ := h m hm
    rw [← Units.eq_inv_mul_iff_mul_eq, ← mul_assoc, ← mul_assoc] at hzu
    exact hzu ▸ hz
  · simp [mul_assoc]

/-- **Left orders under left multiplication by a unit, as an equation.** `O_l(u M) = u O_l(M) u⁻¹`
is the image of `O_l(M)` under conjugation by `u`. -/
theorem leftOrder_span_singleton_mul (M : Submodule R E) (u : Eˣ) :
    (span R {(u : E)} * M).leftOrder =
      M.leftOrder.map (MulSemiringAction.toAlgHom R E (ConjAct.toConjAct u)) := by
  ext x
  simp only [mem_leftOrder_span_singleton_mul_iff, Subalgebra.mem_map,
    MulSemiringAction.toAlgHom_apply, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct]
  exact ⟨fun h => ⟨_, h, by simp [mul_assoc]⟩, fun ⟨y, hy, hyx⟩ => by simpa [← hyx, mul_assoc]⟩

/-- The left ideal of the left order `O_l(M)` consisting of the elements that lie in `M`, i.e.
`M ∩ O_l(M)`. -/
def leftOrderIdeal (M : Submodule R E) : Ideal M.leftOrder where
  carrier := {t | (t : E) ∈ M}
  add_mem' := M.add_mem
  zero_mem' := M.zero_mem
  smul_mem' c _ ht := mem_leftOrder_iff.mp c.property _ ht

@[simp]
theorem mem_leftOrderIdeal {M : Submodule R E} {t : M.leftOrder} :
    t ∈ M.leftOrderIdeal ↔ (t : E) ∈ M :=
  Iff.rfl

end Basic

section Ring

variable {R E : Type*} [CommRing R] [Ring E] [Algebra R E]

/-- Over a ring, the left order of `M` is the multiplier ring of the underlying additive subgroup
of `M` with the `R`-algebra structure added. -/
@[simp]
theorem toSubring_leftOrder (M : Submodule R E) :
    M.leftOrder.toSubring = M.toAddSubgroup.multiplierRing E :=
  SetLike.ext fun _ => by
    simp only [Subalgebra.mem_toSubring, mem_leftOrder_iff, AddSubgroup.mem_multiplierRing,
      Submodule.mem_toAddSubgroup, smul_eq_mul]

end Ring

section IsOrder

variable {R F E : Type*} [CommRing R] [IsNoetherianRing R] [Field F] [Ring E] [Algebra R F]
  [IsFractionRing R F] [Algebra F E] [Algebra R E] [IsScalarTower R F E]

/-- **The left order of a lattice is an order.** Over a noetherian ring `R` with fraction field `F`,
the left order of an `R`-lattice in an `F`-algebra `E` is an `R`-order in `E`. -/
theorem leftOrder_isOrder (M : Submodule R E) [M.IsFullLattice F] :
    TauCeti.IntegralOrder.IsOrder F M.leftOrder := by
  have : IsDomain R := (IsFractionRing.isDomain_iff_isField (K := F)).2 (Field.toIsField F)
  have hspan (v : E) : v ∈ span F (M : Set E) := by
    simp [IsFullLattice.span_eq_top (A := F) (M := M)]
  refine TauCeti.IntegralOrder.isOrder_iff.2
    ⟨Module.Finite.iff_fg (N := Subalgebra.toSubmodule M.leftOrder) |>.2 ?_,
      eq_top_iff.2 fun y _ => ?_⟩
  · -- some `s ∈ R⁰` has `s • 1 ∈ M`, and then `x ↦ s • x = x * (s • 1)` embeds `O_l(M)` into `M`
    obtain ⟨s, hs, hs1⟩ :=
      (fg_span_singleton (1 : E)).exists_smul_mem_of_le_span R⁰ fun v _ => hspan v
    replace hs1 := hs1 1 (mem_span_singleton_self 1)
    have hs' : algebraMap R F s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
    refine fg_of_fg_map_injective (LinearMap.lsmul R E s) (fun x y hxy => ?_)
      ((IsLattice.fg (A := F) (M := M)).of_le (map_le_iff_le_comap.2 fun x hx => ?_))
    · simp only [LinearMap.lsmul_apply, ← algebraMap_smul F s] at hxy
      exact smul_right_injective E hs' hxy
    · simpa [mul_smul_comm] using mem_leftOrder_iff.1 hx _ hs1
  · -- `y * M` is a finitely generated submodule of `E`, so `r • (y * M) ≤ M` for some `r ∈ R⁰`;
    -- then `r • y ∈ O_l(M)` and `y = r⁻¹ • (r • y)`
    obtain ⟨r, hr, hry⟩ := (IsLattice.fg (A := F) (M := M)).map (LinearMap.mulLeft R y)
      |>.exists_smul_mem_of_le_span R⁰ fun v _ => hspan v
    have hmem : r • y ∈ M.leftOrder := fun m hm => by
      rw [smul_mul_assoc]
      exact hry _ (mem_map_of_mem hm)
    have hr' : algebraMap R F r ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hr
    convert smul_mem _ (algebraMap R F r)⁻¹ (subset_span hmem :
      r • y ∈ span F (M.leftOrder : Set E)) using 1
    rw [← algebraMap_smul F r y, smul_smul, inv_mul_cancel₀ hr', one_smul]

end IsOrder

end Submodule

namespace Subalgebra

variable {R E : Type*} [CommSemiring R] [Semiring E] [Algebra R E]

/-- **The left order of an order is itself.** The left order of a subalgebra `Λ`, viewed as an
`R`-submodule, is `Λ`: products stay in `Λ`, and `x = x * 1`. -/
@[simp]
theorem leftOrder_toSubmodule (Λ : Subalgebra R E) : (toSubmodule Λ).leftOrder = Λ :=
  le_antisymm (fun x hx => by simpa using Submodule.mem_leftOrder_iff.1 hx 1 Λ.one_mem)
    fun _ hx _ hm => Λ.mul_mem hx hm

end Subalgebra
