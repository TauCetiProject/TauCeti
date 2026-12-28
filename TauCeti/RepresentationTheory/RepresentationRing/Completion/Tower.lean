/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.AddCommGroup
public import TauCeti.RepresentationTheory.RepresentationRing.Completion.Basic

/-!
# Towers of completed representation rings

Let `G₀ → G₁ → G₂ → ⋯` be a sequence of finite groups, for instance the groups `GLₙ(𝔽_q)` with
their stabilization maps, and let `k` be a field in which all the orders `|Gₙ|` are invertible.
Restriction gives a tower of completed representation rings

`R(G₀)^ ← R(G₁)^ ← R(G₂)^ ← ⋯`,

and this file proves that its `lim¹` vanishes. No surjectivity of the restriction maps is needed.
The completed augmentation ideals `C_{Gₙ}` form a tower of compact Hausdorff groups with continuous
transitions, so their `lim¹` vanishes, and the virtual dimensions form the constant tower `ℤ`.

The limit splits in the same way: `lim R(Gₙ)^ ≃ ℤ × lim C_{Gₙ}`.

For `k = ℂ` the tower is `K⁰(BGₙ)` by the theorem of Atiyah, and its `lim¹` is the obstruction in
the Milnor sequence to identifying `K¹` of the telescope of the `BGₙ` with `lim K¹(BGₙ)`.

## Main definitions

* `TauCeti.completedRepRingTower`, `TauCeti.completedRepRingAugmentationTower`: the towers of the
  `R(Gₙ)^` and of the `C_{Gₙ}`.
* `TauCeti.limCompletedRepRingTowerEquivProd`: `lim R(Gₙ)^ ≃+ ℤ × lim C_{Gₙ}`.

## Main results

* `TauCeti.subsingleton_limOne_completedRepRingAugmentationTower`: `lim¹ C_{Gₙ} = 0`.
* `TauCeti.subsingleton_limOne_completedRepRingTower`: `lim¹ R(Gₙ)^ = 0`.

## References

* M. F. Atiyah, G. B. Segal, *Equivariant K-theory and completion*, J. Differential Geom. 3 (1969),
  1–18.
-/

public section

noncomputable section

namespace TauCeti

open CompactCoefficients

universe u v

variable (k : Type u) [Field k] {G : ℕ → Type v}

section Monoid

variable [∀ n, Monoid (G n)] (φ : ∀ n, G n →* G (n + 1))

/-- The tower `R(G₀)^ ← R(G₁)^ ← ⋯` of completed representation rings of a sequence
`G₀ → G₁ → ⋯`, with restriction as transitions. -/
abbrev completedRepRingTower : Tower where
  obj n := completedRepRing k (G n)
  map n := (completedRepRingRes k (φ n)).toAddMonoidHom

/-- The tower `C_{G₀} ← C_{G₁} ← ⋯` of completed augmentation ideals of a sequence `G₀ → G₁ → ⋯`,
with restriction as transitions. -/
abbrev completedRepRingAugmentationTower : Tower where
  obj n := completedRepRingAugmentationIdeal k (G n)
  map n := completedRepRingAugmentationRes k (φ n)

/-- The virtual dimensions of the terms of a compatible family agree. -/
theorem completedRepRingFinrank_eq_of_mem_lim {x : ∀ n, completedRepRing k (G n)}
    (hx : x ∈ (completedRepRingTower k φ).lim) (n : ℕ) :
    completedRepRingFinrank k (G n) (x n) = completedRepRingFinrank k (G 0) (x 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih, ← (Tower.mem_lim _).1 hx n]
    simp

/-- **The limit of the completed representation rings splits** as `ℤ × lim C_{Gₙ}`: a compatible
family has constant virtual dimension. -/
def limCompletedRepRingTowerEquivProd :
    (completedRepRingTower k φ).lim ≃+ ℤ × (completedRepRingAugmentationTower k φ).lim where
  toFun x := (completedRepRingFinrank k (G 0) (x.val 0),
    ⟨fun n ↦ (completedRepRingEquivProd k (G n) (x.val n)).2, (Tower.mem_lim _).2 fun n ↦ by
      have h := completedRepRingEquivProd_completedRepRingRes (φ n) (x.val (n + 1))
      exact (congrArg Prod.snd h).symm.trans
        (congrArg (fun y ↦ (completedRepRingEquivProd k (G n) y).2)
          ((Tower.mem_lim _).1 x.property n))⟩)
  invFun p := ⟨fun n ↦ (completedRepRingEquivProd k (G n)).symm (p.1, p.2.val n),
    (Tower.mem_lim _).2 fun n ↦ by
      have h := congrArg Subtype.val ((Tower.mem_lim _).1 p.2.property n)
      simpa using h⟩
  left_inv x := Subtype.ext <| funext fun n ↦ by
    rw [ContinuousAddEquiv.symm_apply_eq]
    exact Prod.ext ((completedRepRingFinrank_eq_of_mem_lim k φ x.property n).symm.trans
      (completedRepRingEquivProd_apply_fst (x.val n)).symm) rfl
  right_inv p := by
    refine Prod.ext ?_ (Subtype.ext <| funext fun n ↦ ?_)
    · exact (completedRepRingEquivProd_apply_fst _).symm.trans <|
        congrArg Prod.fst ((completedRepRingEquivProd k (G 0)).apply_symm_apply (p.1, p.2.val 0))
    · exact congrArg Prod.snd <|
        (completedRepRingEquivProd k (G n)).apply_symm_apply (p.1, p.2.val n)
  map_add' x y := by
    refine Prod.ext (map_add _ _ _) (Subtype.ext <| funext fun n ↦ ?_)
    exact congrArg Prod.snd (map_add (completedRepRingEquivProd k (G n)) (x.val n) (y.val n))

/-- The first component of the splitting of the limit is the common virtual dimension. -/
@[simp]
theorem limCompletedRepRingTowerEquivProd_apply_fst (x : (completedRepRingTower k φ).lim) :
    (limCompletedRepRingTowerEquivProd k φ x).1 = completedRepRingFinrank k (G 0) (x.val 0) :=
  (rfl)

/-- The second component of the splitting of the limit is the levelwise difference with the virtual
dimension. -/
@[simp]
theorem coe_limCompletedRepRingTowerEquivProd_apply_snd (x : (completedRepRingTower k φ).lim)
    (n : ℕ) :
    ((limCompletedRepRingTowerEquivProd k φ x).2.val n : completedRepRing k (G n)) =
      x.val n - completedRepRingFinrank k (G n) (x.val n) :=
  coe_completedRepRingEquivProd_apply_snd _

/-- The inverse of the splitting of the limit is levelwise addition. -/
@[simp]
theorem coe_limCompletedRepRingTowerEquivProd_symm_apply
    (p : ℤ × (completedRepRingAugmentationTower k φ).lim) (n : ℕ) :
    ((limCompletedRepRingTowerEquivProd k φ).symm p).val n =
      (p.1 : completedRepRing k (G n)) + (p.2.val n : completedRepRing k (G n)) :=
  completedRepRingEquivProd_symm_apply _

end Monoid

section Group

variable [∀ n, Group (G n)] [∀ n, NeZero (Nat.card (G n) : k)] (φ : ∀ n, G n →* G (n + 1))

/-- **The `lim¹` of the completed augmentation ideals vanishes**, for a sequence of finite groups
whose orders are invertible in `k`: they are compact Hausdorff groups. -/
theorem subsingleton_limOne_completedRepRingAugmentationTower :
    Subsingleton (completedRepRingAugmentationTower k φ).limOne :=
  Tower.subsingleton_limOne_of_compactSpace _ fun n ↦
    continuous_completedRepRingAugmentationRes (φ n)

/-- **The `lim¹` of the completed representation rings vanishes**, for a sequence of finite groups
whose orders are invertible in `k`. No surjectivity of the restriction maps is assumed. -/
theorem subsingleton_limOne_completedRepRingTower :
    Subsingleton (completedRepRingTower k φ).limOne := by
  -- The levelwise exact sequence `0 → C_{Gₙ} → R(Gₙ)^ → ℤ → 0`, with `ℤ` lifted to the universe of
  -- the completed representation rings.
  let Z : Tower.{max u v} := ⟨fun _ ↦ ULift ℤ, fun _ ↦ .id _⟩
  let ι : Tower.Hom (completedRepRingAugmentationTower k φ) (completedRepRingTower k φ) :=
    { app n := (completedRepRingAugmentationIdeal k (G n)).subtype.toAddMonoidHom
      comm n x := by simp }
  let d : Tower.Hom (completedRepRingTower k φ) Z :=
    { app n := AddEquiv.ulift.symm.toAddMonoidHom.comp (completedRepRingFinrank k (G n))
      comm n x := by simp [Z] }
  have := subsingleton_limOne_completedRepRingAugmentationTower k φ
  have : Subsingleton Z.limOne :=
    Z.subsingleton_limOne_of_surjective fun _ ↦ Function.surjective_id
  refine Tower.subsingleton_limOne_of_exact ι d (fun n x ↦ ?_)
    fun n m ↦ ⟨(AddEquiv.ulift m : ℤ), ?_⟩
  · simp [ι, d]
  · simp [d]

end Group

end TauCeti
