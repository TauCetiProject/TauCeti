/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.SimpleModule.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Submodules of a simple module tensored with a multiplicity space

Let `A` be an algebra over a field `k`, let `S` be a simple `A`-module whose only `A`-linear
endomorphisms are the scalars of `k`, and let `V` be a vector space over `k`. Let `A` act on
`S ⊗ V` through `S`. Then `W ↦ S ⊗ W` is an isomorphism from the lattice of subspaces of `V` to the
lattice of `A`-submodules of `S ⊗ V`. Nothing is asked of the field or of the dimensions.

This is used to prove that a tensor product is simple over a larger algebra `B`, as in Steinberg's
tensor product theorem. There `A` is the small quantum group, `S` is a simple module of restricted
highest weight and `V` is a Frobenius pullback, on which `A` acts trivially. A `B`-submodule of
`S ⊗ V` is an `A`-submodule, hence of the form `S ⊗ W`, and it remains to see that `W` is stable
under the operators by which `B` acts on `V`. A divided power acts on `S ⊗ V` by a sum
`∑ j ≤ n, aₙⱼ ⊗ cⱼ`, and `TauCeti.apply_mem_multiplicitySubspace_of_sum_map_mem` deduces from
`aₙₙ ≠ 0` that `W` is stable under every `cₙ`.

## Main definitions

* `TauCeti.multiplicitySubspace`: the subspace of all `v` with `s ⊗ v ∈ P` for every `s`.
* `TauCeti.tensorSubmodule`: the `A`-submodule `S ⊗ W` of `S ⊗ V`.
* `TauCeti.tensorSubmoduleOrderIso`: the isomorphism of lattices.

## Main results

* `TauCeti.tensorSubmodule_multiplicitySubspace`: every `A`-submodule of `S ⊗ V` is `S ⊗ W`.
* `TauCeti.apply_mem_multiplicitySubspace_of_sum_map_mem`: stability of `W` under a family of
  operators, from the stability of `S ⊗ W` under a triangular family.
* `TauCeti.eq_bot_or_eq_top_of_sum_map_mem`: the resulting criterion for `S ⊗ V` to have no
  proper nonzero stable submodule.
-/

public section

open Module TensorProduct

namespace TauCeti

variable {k A S V : Type*} [Field k] [Ring A] [Algebra k A] [AddCommGroup S] [Module k S]
  [Module A S] [IsScalarTower k A S] [AddCommGroup V] [Module k V]

/-- The subspace of all `v : V` with `s ⊗ v ∈ P` for every `s : S`. -/
def multiplicitySubspace (P : Submodule A (S ⊗[k] V)) : Submodule k V where
  carrier := {v | ∀ s : S, s ⊗ₜ[k] v ∈ P}
  add_mem' hv hw s := by rw [tmul_add]; exact add_mem (hv s) (hw s)
  zero_mem' s := by rw [tmul_zero]; exact zero_mem P
  smul_mem' c v hv s := by rw [← smul_tmul]; exact hv (c • s)

@[simp]
theorem mem_multiplicitySubspace {P : Submodule A (S ⊗[k] V)} {v : V} :
    v ∈ multiplicitySubspace P ↔ ∀ s : S, s ⊗ₜ[k] v ∈ P :=
  Iff.rfl

variable (A S) in
/-- The `A`-submodule `S ⊗ W` of `S ⊗ V`, for a subspace `W` of `V`. -/
def tensorSubmodule (W : Submodule k V) : Submodule A (S ⊗[k] V) :=
  LinearMap.range (AlgebraTensorModule.lTensor A S W.subtype)

theorem tmul_mem_tensorSubmodule {W : Submodule k V} {v : V} (hv : v ∈ W) (s : S) :
    s ⊗ₜ[k] v ∈ tensorSubmodule A S W :=
  ⟨s ⊗ₜ ⟨v, hv⟩, by simp⟩

/-- `S ⊗ W` is contained in `P` exactly when `W` is contained in the multiplicity subspace. -/
theorem tensorSubmodule_le_iff {W : Submodule k V} {P : Submodule A (S ⊗[k] V)} :
    tensorSubmodule A S W ≤ P ↔ W ≤ multiplicitySubspace P := by
  refine ⟨fun h v hv s => h (tmul_mem_tensorSubmodule hv s), ?_⟩
  rintro h _ ⟨x, rfl⟩
  induction x with
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | tmul s w => simpa using h w.property s

/-- The multiplicity subspace of `S ⊗ W` is `W`, for `S` nonzero. -/
@[simp]
theorem multiplicitySubspace_tensorSubmodule [Nontrivial S] (W : Submodule k V) :
    multiplicitySubspace (tensorSubmodule A S W) = W := by
  refine le_antisymm (fun v hv => ?_) (tensorSubmodule_le_iff.1 le_rfl)
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k hs
  -- Contracting with a functional `f` such that `f s = 1` maps `S ⊗ W` to `W` and `s ⊗ v` to `v`.
  obtain ⟨x, hx⟩ := hv s
  have key (y : S ⊗[k] W) :
      TensorProduct.lid k V (f.rTensor V (AlgebraTensorModule.lTensor A S W.subtype y)) ∈ W := by
    induction y with
    | add y z hy hz => simp only [map_add]; exact add_mem hy hz
    | tmul t w => simpa using W.smul_mem (f t) w.property
  simpa [hx, hf] using key x

section Simple

variable [IsSimpleModule A S]

/-- If `S` is simple, one pure tensor `s ⊗ v` in `P` with `s ≠ 0` puts `v` in the multiplicity
subspace. -/
theorem mem_multiplicitySubspace_of_tmul_mem {P : Submodule A (S ⊗[k] V)} {s : S} (hs : s ≠ 0)
    {v : V} (h : s ⊗ₜ[k] v ∈ P) : v ∈ multiplicitySubspace P := fun t => by
  obtain ⟨a, rfl⟩ := IsSimpleModule.toSpanSingleton_surjective A hs t
  simpa [smul_tmul'] using P.smul_mem a h

/-- **Every `A`-submodule of `S ⊗ V` is `S ⊗ W`**, if `S` is simple and its endomorphisms are
scalars. -/
theorem tensorSubmodule_multiplicitySubspace
    (hEnd : Function.Surjective (algebraMap k (Module.End A S))) (P : Submodule A (S ⊗[k] V)) :
    tensorSubmodule A S (multiplicitySubspace P) = P := by
  classical
  refine le_antisymm (tensorSubmodule_le_iff.2 le_rfl) fun x hx => ?_
  let b := Basis.ofVectorSpace k S
  obtain ⟨v, rfl⟩ := (equivFinsuppOfBasisLeft b).symm.surjective x
  rw [equivFinsuppOfBasisLeft_symm_apply] at hx ⊢
  refine sum_mem fun i hi => tmul_mem_tensorSubmodule ?_ _
  -- By density some `a : A` maps `b i` to itself and kills the other basis vectors that occur.
  let g : S →ₗ[k] S := (b.coord i).smulRight (b i)
  let f : Module.End (Module.End A S) S :=
    { toFun := g
      map_add' := map_add g
      map_smul' := fun φ s => by
        obtain ⟨c, rfl⟩ := hEnd φ
        simp }
  obtain ⟨a, ha⟩ := jacobson_density f (v.support.image b)
  refine mem_multiplicitySubspace_of_tmul_mem (b.ne_zero i) ?_
  have h := P.smul_mem a hx
  rw [Finsupp.sum, Finset.smul_sum, Finset.sum_eq_single i] at h
  · simpa [smul_tmul', ← ha _ (Finset.mem_image_of_mem b hi), f, g] using h
  · intro j hj hji
    simp [smul_tmul', ← ha _ (Finset.mem_image_of_mem b hj), f, g, hji]
  · exact fun h => absurd hi h

/-- The lattice of `A`-submodules of `S ⊗ V` is the lattice of subspaces of `V`, if `S` is simple
and its endomorphisms are scalars. -/
def tensorSubmoduleOrderIso (hEnd : Function.Surjective (algebraMap k (Module.End A S))) :
    Submodule k V ≃o Submodule A (S ⊗[k] V) where
  toFun := tensorSubmodule A S
  invFun := multiplicitySubspace
  left_inv W := by
    have := IsSimpleModule.nontrivial A S
    exact multiplicitySubspace_tensorSubmodule W
  right_inv := tensorSubmodule_multiplicitySubspace hEnd
  map_rel_iff' {W W'} := by
    have := IsSimpleModule.nontrivial A S
    exact tensorSubmodule_le_iff.trans
      (iff_of_eq (congrArg (W ≤ ·) (multiplicitySubspace_tensorSubmodule W')))

@[simp]
theorem tensorSubmoduleOrderIso_apply
    (hEnd : Function.Surjective (algebraMap k (Module.End A S))) (W : Submodule k V) :
    tensorSubmoduleOrderIso hEnd W = tensorSubmodule A S W :=
  (rfl)

@[simp]
theorem tensorSubmoduleOrderIso_symm_apply
    (hEnd : Function.Surjective (algebraMap k (Module.End A S))) (P : Submodule A (S ⊗[k] V)) :
    (tensorSubmoduleOrderIso hEnd).symm P = multiplicitySubspace P :=
  (rfl)

/-! ### Stability of the multiplicity subspace -/

/-- **Stability under a triangular family.** Let `S` be simple, and let `Tₙ = ∑ j ≤ n, aₙⱼ ⊗ cⱼ`
with `aₙₙ ≠ 0`, for operators `aₙⱼ` on `S` and `cⱼ` on `V`. If `P` is stable under every `Tₙ`, then
the multiplicity subspace of `P` is stable under every `cₙ`. -/
theorem apply_mem_multiplicitySubspace_of_sum_map_mem {P : Submodule A (S ⊗[k] V)}
    {a : ℕ → ℕ → Module.End k S} {c : ℕ → Module.End k V} (ha : ∀ n, a n n ≠ 0)
    (hP : ∀ n, ∀ x ∈ P, ∑ j ∈ Finset.range (n + 1), TensorProduct.map (a n j) (c j) x ∈ P)
    (n : ℕ) {v : V} (hv : v ∈ multiplicitySubspace P) : c n v ∈ multiplicitySubspace P := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨s, hs⟩ := DFunLike.ne_iff.1 (ha n)
    refine mem_multiplicitySubspace_of_tmul_mem (by simpa using hs) (s := a n n s) ?_
    have h := hP n _ (hv s)
    rw [Finset.sum_range_succ] at h
    simpa using (P.add_mem_iff_right (sum_mem fun j hj => by
      simpa using ih j (Finset.mem_range.1 hj) (a n j s))).1 h

/-- **A criterion for `S ⊗ V` to be simple.** Let `S` be a simple `A`-module whose endomorphisms are
scalars, and let `Tₙ = ∑ j ≤ n, aₙⱼ ⊗ cⱼ` be triangular families as in
`apply_mem_multiplicitySubspace_of_sum_map_mem`, indexed by `i : I`. If `V` has no proper nonzero
subspace stable under all the operators `cₙ`, then `S ⊗ V` has no proper nonzero `A`-submodule
stable under all the `Tₙ`. -/
theorem eq_bot_or_eq_top_of_sum_map_mem {I : Type*}
    (hEnd : Function.Surjective (algebraMap k (Module.End A S)))
    {a : I → ℕ → ℕ → Module.End k S} {c : I → ℕ → Module.End k V} (ha : ∀ i n, a i n n ≠ 0)
    (hV : ∀ W : Submodule k V, (∀ i n, ∀ v ∈ W, c i n v ∈ W) → W = ⊥ ∨ W = ⊤)
    (P : Submodule A (S ⊗[k] V))
    (hP : ∀ i n, ∀ x ∈ P,
      ∑ j ∈ Finset.range (n + 1), TensorProduct.map (a i n j) (c i j) x ∈ P) :
    P = ⊥ ∨ P = ⊤ := by
  have h := hV (multiplicitySubspace P) fun i n v hv =>
    apply_mem_multiplicitySubspace_of_sum_map_mem (ha i) (hP i) n hv
  rwa [← tensorSubmoduleOrderIso_symm_apply hEnd, map_eq_bot_iff, map_eq_top_iff] at h

end Simple

end TauCeti
