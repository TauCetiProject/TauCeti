/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Colimit.DirectLimit
public import TauCeti.Algebra.Colimit.CommonStage
public import Mathlib.Algebra.Ring.Idempotent
import Mathlib.Data.Fintype.Order

/-!
# Idempotents in directed colimits

An idempotent in a directed colimit of types with multiplication comes from an idempotent at a
finite stage. Finitely many idempotents can be lifted simultaneously, above any prescribed stage.
No injectivity of the transition maps is required: an arbitrary lift need
not be idempotent, but its idempotence equation holds at a later stage.

These lifts allow finite products of quotients by idempotents, hence totally split algebras
with varying ranks, to be constructed over a single stage of a directed system.
-/

public section

open _root_.DirectLimit

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] {G : ι → Type*}
  [∀ i, Mul (G i)] {H : ∀ ⦃i j : ι⦄, i ≤ j → Type*} {f : ∀ i j h, H (i := i) (j := j) h}
  [∀ i j h, FunLike (H (i := i) (j := j) h) (G i) (G j)]
  [∀ i j h, MulHomClass (H (i := i) (j := j) h) (G i) (G j)]
  [DirectedSystem G (f · · ·)]

/-- If the image of a stage element in a directed colimit is idempotent, its image at some
later stage is already idempotent. -/
theorem IsIdempotentElem.exists_ge_isIdempotentElem {i : ι} {x : G i}
    (hx : IsIdempotentElem (⟦⟨i, x⟩⟧ : _root_.DirectLimit G f)) :
    ∃ j, ∃ hij : i ≤ j, IsIdempotentElem (f i j hij x) := by
  have heq : (⟦⟨i, x * x⟩⟧ : _root_.DirectLimit G f) = ⟦⟨i, x⟩⟧ := by
    simpa only [mul_def] using hx.eq
  obtain ⟨j, hij, _, hj⟩ := Quotient.eq.mp heq
  exact ⟨j, hij, by simpa only [IsIdempotentElem, map_mul] using hj⟩

namespace TauCeti.DirectLimit

/-- Every finite family of idempotents in a directed colimit lifts to idempotents at a common
stage above any prescribed index. The finite family and individual stages may be empty. -/
theorem exists_ge_forall_isIdempotentElem_eq {κ : Type*} [Finite κ]
    (e : κ → _root_.DirectLimit G f) (he : ∀ k, IsIdempotentElem (e k)) (i : ι) :
    ∃ j, i ≤ j ∧ ∃ e' : κ → G j,
      (∀ k, IsIdempotentElem (e' k)) ∧ ∀ k, (⟦⟨j, e' k⟩⟧ : _root_.DirectLimit G f) = e k := by
  classical
  have : Nonempty ι := ⟨i⟩
  let := Fintype.ofFinite κ
  -- Option supplies defaults for the common-stage API even when some stages are empty.
  let S (j : ι) : Set (Option (G j)) :=
    Set.range fun x : {x : G j // IsIdempotentElem x} ↦ some x.val
  have hX : ∀ z ∈ Finset.univ.image (some ∘ e),
      ∃ j, ∃ a ∈ S j,
        (Option.map (fun x ↦ (⟦⟨j, x⟩⟧ : _root_.DirectLimit G f)) a) = z := by
    rintro _ hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a, x, hx⟩ := exists_eq_mk f (e k)
    obtain ⟨b, hab, hb⟩ := (hx ▸ he k).exists_ge_isIdempotentElem
    exact ⟨b, some (f a b hab x), ⟨⟨_, hb⟩, rfl⟩, by simp [hx]⟩
  obtain ⟨c, g, hg⟩ := exists_lift_mem
    (t := fun i j h ↦ Option.map (f i j h))
    (φ := fun j ↦ Option.map fun x ↦ (⟦⟨j, x⟩⟧ : _root_.DirectLimit G f))
    (fun i j h a ↦ by cases a <;> simp) S
    (fun i j h _ ⟨a, ha⟩ ↦ ⟨⟨f i j h a.val, a.property.map _⟩, by simp [← ha]⟩)
    (Finset.univ.image (some ∘ e)) hX
  have hm (k : κ) : some (e k) ∈ Finset.univ.image (some ∘ e) :=
    Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
  choose a ha using fun k ↦ (hg _ (hm k)).1
  obtain ⟨j, hij, hcj⟩ := exists_ge_ge i c
  refine ⟨j, hij, fun k ↦ f c j hcj (a k).val,
    fun k ↦ (a k).property.map _, fun k ↦ ?_⟩
  have hk := (hg _ (hm k)).2
  rw [← ha k] at hk
  simpa only [mk_apply, Option.map_some, Option.some.injEq] using hk

end TauCeti.DirectLimit
