/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Restriction, translation and splitting off the zero term of infinite products and sums

In a complete commutative uniform group, a family that is multipliable (or summable) outside a
finite index set `S` remains multipliable (or summable) outside any larger finite set `T ⊇ S`. The
product (or sum) of a multipliable (or summable) family over a subset depends continuously on the
subset, for pointwise convergence.

For a family `F : G → G → α` of two variables on a group `G`, the substitution `x ↦ sx` turns
the product (or sum) of `F(sx, x)` over `x` into that of `F(x, s⁻¹x)`. Likewise `x ↦ xs⁻¹` turns
that of `F(x, xs)` into that of `F(xs⁻¹, x)`, convergence included; for sums over `ℤ` this moves a
shift from the vectors of an expansion `∑ₙ bₙ e (n + s)` to its coefficients.

For a family indexed by a group with zero `G₀`, the product (or sum) over the units `G₀ˣ` is the
product over `G₀` with the factor at `0` replaced by `1` (or the term at `0` by `0`), and in a
Hausdorff commutative group with continuous multiplication a multipliable (or summable) family
over `G₀` is its value at `0` times (or plus) its product (or sum) over `G₀ˣ`.

## Main results

* `TauCeti.multipliable_notMem_of_subset`, `TauCeti.summable_notMem_of_subset`: restricting a
  multipliable or summable family from `{i // i ∉ S}` to `{i // i ∉ T}` for `S ⊆ T`.
* `Multipliable.tendsto_tprod_subtype`, `Summable.tendsto_tsum_subtype`: if the sets `S u`
  converge pointwise to `S₀` inside a set on which `φ` is multipliable or summable, then the
  products or sums of `φ` over `S u` converge to the one over `S₀`.
* `TauCeti.tprod_mul_left_eq_tprod_inv_mul`, `TauCeti.tsum_mul_left_eq_tsum_inv_mul`:
  `∏' x, F (s * x) x = ∏' x, F x (s⁻¹ * x)` and `∑' x, F (s * x) x = ∑' x, F x (s⁻¹ * x)`.
* `TauCeti.hasProd_mul_right_iff_hasProd_div`, `TauCeti.hasSum_add_right_iff_hasSum_sub`:
  `F x (x * s)` has product `a` if and only if `F (x / s) x` does, and `F x (x + s)` has sum `a`
  if and only if `F (x - s) x` does.
* `TauCeti.tprod_units_eq_tprod_update_zero`, `TauCeti.tsum_units_eq_tsum_update_zero`: the
  product or sum over the units of a group with zero, with no convergence hypothesis.
* `Multipliable.tprod_eq_mul_tprod_units`, `Summable.tsum_eq_add_tsum_units` (in the root
  namespace, for dot notation on `hf : Multipliable f` / `hf : Summable f`):
  `∏' x, f x = f 0 * ∏' u : G₀ˣ, f u` and `∑' x, f x = f 0 + ∑' u : G₀ˣ, f u`.
-/

public section

namespace TauCeti

/-- Multipliability outside a finite set `S` implies multipliability outside any larger finite set
`T ⊇ S`. -/
@[to_additive /-- Summability outside a finite set `S` implies summability outside any larger
finite set `T ⊇ S`. -/]
theorem multipliable_notMem_of_subset {ι α : Type*} [CommGroup α] [UniformSpace α]
    [IsUniformGroup α] [CompleteSpace α] {S T : Finset ι} (hST : S ⊆ T) (g : ι → α)
    (hconv : Multipliable fun i : {i // i ∉ S} ↦ g i.val) :
    Multipliable fun i : {i // i ∉ T} ↦ g i.val :=
  let incl : {i // i ∉ T} → {i // i ∉ S} := fun i ↦ ⟨i.val, fun h ↦ i.property (hST h)⟩
  hconv.comp_injective (i := incl) fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

end TauCeti

open Filter Set Topology in
/-- If each index is eventually in `S u` exactly when it is in `S₀`, and `S u` is eventually
contained in a set on which `φ` is multipliable, then the products of `φ` over `S u` tend to its
product over `S₀`. -/
@[to_additive /-- If each index is eventually in `S u` exactly when it is in `S₀`, and `S u` is
eventually contained in a set on which `φ` is summable, then the sums of `φ` over `S u` tend to its
sum over `S₀`. Absolute summability is not needed. -/]
theorem Multipliable.tendsto_tprod_subtype {α ι M : Type*} [CommGroup M] [UniformSpace M]
    [IsUniformGroup M] [CompleteSpace M] [T2Space M] {l : Filter α} {S : α → Set ι} {S₀ B : Set ι}
    {φ : ι → M} (hφ : Multipliable fun s : B ↦ φ s) (hS : ∀ s, ∀ᶠ u in l, s ∈ S u ↔ s ∈ S₀)
    (hB : ∀ᶠ u in l, S u ⊆ B) :
    Tendsto (fun u ↦ ∏' s : S u, φ s) l (𝓝 (∏' s : S₀, φ s)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hS₀ : S₀ ⊆ B := fun s hs ↦ by
    obtain ⟨u, hu, huB⟩ := ((hS s).and hB).exists
    exact huB (hu.2 hs)
  have hψ : Multipliable (B.mulIndicator φ) := multipliable_subtype_iff_mulIndicator.1 hφ
  have hφψ {A : Set ι} (hA : A ⊆ B) : ∏' s : A, φ s = ∏' s : A, B.mulIndicator φ s :=
    tprod_congr fun s ↦ (mulIndicator_of_mem (hA s.property) φ).symm
  rw [hφψ hS₀, ← tendsto_div_nhds_one_iff]
  intro e he
  obtain ⟨d, hd, hde⟩ := exists_nhds_split_inv he
  obtain ⟨T, hT⟩ := hψ.tprod_vanishing hd
  -- Split off the factors in the finite set `T`, outside which all products are small.
  have hsplit (A : Set ι) : ∏' s : A, B.mulIndicator φ s =
      (∏' s : ↥(A ∩ T), B.mulIndicator φ s) * ∏' s : ↥(A \ T), B.mulIndicator φ s := by
    rw [← (hψ.subtype _).tprod_union_of_disjoint disjoint_sdiff_inter.symm (hψ.subtype _),
      inter_union_sdiff]
  rw [mem_map]
  filter_upwards [hB, T.eventually_all.2 fun s _ ↦ hS s] with u huB huT
  have hinter : S u ∩ T = S₀ ∩ T := by
    ext s
    exact and_congr_left fun hs ↦ huT s hs
  rw [mem_preimage, hφψ huB, hsplit (S u), hsplit S₀, hinter, mul_div_mul_left_eq_div]
  exact hde _ (hT _ disjoint_sdiff_left) _ (hT _ disjoint_sdiff_left)

namespace TauCeti

/-- For `s` in a group `G`, the product of `F(sx, x)` over `x` is the product of `F(x, s⁻¹x)`, by
the substitution `x ↦ sx`. -/
@[to_additive (dont_translate := G) tsum_mul_left_eq_tsum_inv_mul /-- For `s` in a group `G`,
the sum of `F(sx, x)` over `x` is the sum of `F(x, s⁻¹x)`, by the substitution `x ↦ sx`. -/]
theorem tprod_mul_left_eq_tprod_inv_mul {G α : Type*} [Group G] [CommMonoid α]
    [TopologicalSpace α] (F : G → G → α) (s : G) :
    ∏' x, F (s * x) x = ∏' x, F x (s⁻¹ * x) := by
  have h := (Equiv.mulLeft s).tprod_eq fun x ↦ F x (s⁻¹ * x)
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left] at h
  exact h

/-- For `F : G → G → α`, the family `F x (x * s)` has product `a` if and only if the family
`F (x / s) x` does. -/
@[to_additive /-- For `F : G → G → α`, the family `F x (x + s)` has sum `a` if and only if the
family `F (x - s) x` does. In particular `∑ₙ b n • e (n + s) = ∑ₙ b (n - s) • e n`. -/]
theorem hasProd_mul_right_iff_hasProd_div {G α : Type*} [Group G] [CommMonoid α]
    [TopologicalSpace α] (F : G → G → α) (s : G) {a : α} :
    HasProd (fun x ↦ F x (x * s)) a ↔ HasProd (fun x ↦ F (x / s) x) a := by
  simpa [Function.comp_def] using (Equiv.mulRight s).hasProd_iff (f := fun x ↦ F (x / s) x)

section Units

variable {G₀ α : Type*} [GroupWithZero G₀]

/-- The product over the units of a group with zero `G₀` is the product over `G₀` with the factor
at `0` replaced by `1`. No convergence hypothesis is needed. -/
@[to_additive (dont_translate := G₀) tsum_units_eq_tsum_update_zero /-- The sum over the units
of a group with zero `G₀` is the sum over `G₀` with the term at `0` replaced by `0`. No
convergence hypothesis is needed. -/]
theorem tprod_units_eq_tprod_update_zero [DecidableEq G₀] [CommMonoid α] [TopologicalSpace α]
    (f : G₀ → α) :
    ∏' u : G₀ˣ, f u = ∏' x, Function.update f 0 1 x := by
  refine (tprod_congr fun u : G₀ˣ ↦ ?_).trans
    (Units.val_injective.tprod_eq (f := Function.update f 0 1) fun x hx ↦ ?_)
  · rw [Function.update_of_ne u.ne_zero]
  · have hx0 : x ≠ 0 := by rintro rfl; exact hx (Function.update_self ..)
    exact ⟨Units.mk0 x hx0, rfl⟩

end Units

end TauCeti

section Units

variable {G₀ α : Type*} [GroupWithZero G₀]

/-- In a Hausdorff commutative group with continuous multiplication, a multipliable family indexed
by a group with zero `G₀` is its value at `0` times its product over the units `G₀ˣ`. -/
@[to_additive (dont_translate := G₀) Summable.tsum_eq_add_tsum_units /-- In a Hausdorff
commutative additive group with continuous addition, a summable family indexed by a group with
zero `G₀` is its value at `0` plus its sum over the units `G₀ˣ`. -/]
protected theorem Multipliable.tprod_eq_mul_tprod_units [CommGroup α] [TopologicalSpace α]
    [ContinuousMul α] [T2Space α] {f : G₀ → α} (hf : Multipliable f) :
    ∏' x, f x = f 0 * ∏' u : G₀ˣ, f u := by
  classical
  have hu : Multipliable (Function.update f 0 1) :=
    ((hasProd_ite_eq 0 (f 0)⁻¹).mul hf.hasProd).multipliable.congr fun x ↦ by
      by_cases hx : x = 0 <;> simp [hx]
  rw [Multipliable.tprod_eq_mul_tprod_ite' 0 hu, TauCeti.tprod_units_eq_tprod_update_zero]
  congr 1
  exact tprod_congr fun x ↦ by by_cases hx : x = 0 <;> simp [hx, Function.update_of_ne]

end Units
