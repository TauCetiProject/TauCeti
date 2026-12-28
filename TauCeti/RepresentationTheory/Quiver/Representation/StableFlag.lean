/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Representation.Space
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.LinearAlgebra.LinearMap.FlagCompatible

/-!
# Representations stabilizing a flag of graded subspaces

Let `V` be a family of finite-dimensional vector spaces indexed by the vertices of a quiver `Q`, and
`E_V` its representation space. A *flag of type* `(c, m)`, for a sequence `c = (c₀, …, c_(n-1))` of
vertices and multiplicities `m = (m₀, …, m_(n-1))`, is an increasing sequence
`0 = W 0 ⊆ ⋯ ⊆ W n = V` of graded subspaces whose `l`-th step `W (l + 1) / W l` has dimension `m l`
at the vertex `c l` and `0` at every other vertex. A point `x ∈ E_V` *stabilizes* the flag when
every `W l` is a subrepresentation, `x e (W l a) ⊆ W l b` for every arrow `e : a ⟶ b`.

The pairs `(x, W)` with `W` of type `(c, m)` stabilized by `x` form Lusztig's variety
`\tilde F_(c,m)`, whose projection to `E_V` is the map `π_(c,m)` that defines Lusztig's sheaves.
Its fibre over the flag `W` is the linear subspace `familyInvariant W ⊆ E_V` of the points
stabilizing `W`. This file computes the dimension of that fibre, which is the rank of
`\tilde F_(c,m)` as a vector bundle over the variety of flags of type `(c, m)`, and shows that a
point stabilizing such a flag is nilpotent when `Q` has no loops, so that `π_(c,m)` takes values in
the nilpotent locus.

These are statements about points and linear subspaces: the variety of flags and
`\tilde F_(c,m)` are not constructed as schemes here.

## Main definitions

* `TauCeti.RepresentationSpace.familyInvariant W`: the subspace of points of `E_V` stabilizing
  every member of a family `W` of graded subspaces of `V`.
* `TauCeti.RepresentationSpace.invariant W`: the points of `E_V` stabilizing a single graded
  subspace `W`, the space `F_W` of Schiffmann (1.13).
* `TauCeti.IsFlagOfType W c m`: `W` is a flag of type `(c, m)` in `V`.

## Main results

* `TauCeti.RepresentationSpace.finrank_familyInvariant`: for a finite quiver and an increasing
  flag `0 = W 0 ⊆ ⋯ ⊆ W n = V`, the points stabilizing the flag form a space of dimension
  `Σ_(a, b) #(a ⟶ b) · Σ_(l < n) (dim W (l + 1) a - dim W l a) · dim W (l + 1) b`.
* `TauCeti.IsFlagOfType.finrank_familyInvariant`: for a flag of type `(c, m)`
  this is `Σ_(a, b) #(a ⟶ b) · Σ m_l m_l'` over the pairs `l' ≤ l` with `c l = a`, `c l' = b`.
* `TauCeti.IsFlagOfType.finrank_familyInvariant_one`: for a quiver without
  loops and a complete flag of type `c` (all `m l = 1`), it is
  `Σ_(a, b) #(a ⟶ b) · #{(l', l) | l' < l, c l = a, c l' = b}`.
* `TauCeti.IsFlagOfType.finrank_eq_sum`: the dimension vector of a flag of
  type `(c, m)` is `dim V j = Σ_(c l = j) m l`.
* `TauCeti.RepresentationSpace.smul_mem_familyInvariant_iff` and
  `TauCeti.IsFlagOfType.map`: `G_V` acts on flags of type `(c, m)` and on the
  pairs `(x, W)` with `x` stabilizing `W`.
* `TauCeti.RepresentationSpace.familyInvariant_eq_iInf_invariant`: the stabilizer of a family of
  graded subspaces is the intersection of the stabilizers `F_W` of its members.
* `TauCeti.RepresentationSpace.smul_mem_invariant_iff` and
  `TauCeti.RepresentationSpace.congr_mem_invariant_iff`: `G_V` carries `F_W` to `F_(g W)`, and
  transport along `φ : V ≃ V'` carries `F_W` to `F_(φ W)`.
* `TauCeti.IsFlagOfType.apply_mem_pred` and `TauCeti.IsFlagOfType.pathMap_mem`: over a quiver
  without loops, a point stabilizing a flag of type `(c, m)` lowers it by one step along every
  arrow, and by the length of the path along every path.
* `TauCeti.IsFlagOfType.mem_nilpotentLocus`: over a quiver without loops,
  every point stabilizing a flag of some type is nilpotent.

## References

* M. Varagnolo and E. Vasserot, *Canonical bases and KLR-algebras*, J. reine angew. Math. 659
  (2011), §1.1.
* G. Lusztig, *Quivers, perverse sheaves, and quantized enveloping algebras*, J. Amer. Math. Soc. 4
  (1991), §1.
* O. Schiffmann, *Lectures on canonical and crystal bases of Hall algebras*, arXiv:0910.4460,
  §1.3, diagrams (1.10) and (1.13).
-/

public section

namespace TauCeti

open CategoryTheory Module Finset

universe u v w t t'

variable {k : Type u} {Q : Type v} [CommRing k]
variable {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

namespace RepresentationSpace

/-! ### The points stabilizing a family of graded subspaces -/

section FamilyInvariant

variable [Quiver.{w} Q] {ι : Type*}

/-- The points of the representation space stabilizing every member of a family `W` of graded
subspaces of `V`: those `x` with `x e (W l a) ⊆ W l b` for every index `l` and every arrow
`e : a ⟶ b`, that is, for which every `W l` is a subrepresentation. -/
def familyInvariant (W : ι → ∀ i, Submodule k (V i)) : Submodule k (RepresentationSpace k V) where
  carrier := {x | ∀ l (a b : Q) (e : a ⟶ b), ∀ v ∈ W l a, x a b e v ∈ W l b}
  add_mem' hx hy l a b e v hv := add_mem (hx l a b e v hv) (hy l a b e v hv)
  zero_mem' _ _ _ _ _ _ := zero_mem _
  smul_mem' c _ hx l a b e v hv := Submodule.smul_mem _ c (hx l a b e v hv)

@[simp]
theorem mem_familyInvariant {W : ι → ∀ i, Submodule k (V i)} {x : RepresentationSpace k V} :
    x ∈ familyInvariant W ↔ ∀ l (a b : Q) (e : a ⟶ b), ∀ v ∈ W l a, x a b e v ∈ W l b :=
  Iff.rfl

/-- A point stabilizes every member of `W` exactly when, on every arrow `e : a ⟶ b`, it is a map
`V a → V b` compatible with all the pairs `(W l a, W l b)`. -/
theorem mem_familyInvariant_iff_compatibleMaps {W : ι → ∀ i, Submodule k (V i)}
    {x : RepresentationSpace k V} :
    x ∈ familyInvariant W ↔
      ∀ (a b : Q) (e : a ⟶ b), x a b e ∈ ⨅ l, (W l a).compatibleMaps (W l b) := by
  simp only [mem_familyInvariant, Submodule.mem_iInf, Submodule.mem_compatibleMaps,
    IsMemLE.le_iff_mem_imp_mem, Submodule.mem_comap]
  exact ⟨fun h a b e l ↦ h l a b e, fun h l a b e ↦ h a b e l⟩

/-- The points stabilizing `W` split arrow by arrow into maps compatible with `W` at both ends. -/
private def familyInvariantEquiv (W : ι → ∀ i, Submodule k (V i)) :
    familyInvariant W ≃ₗ[k]
      ∀ (a b : Q) (_ : a ⟶ b), ↥(⨅ l, (W l a).compatibleMaps (W l b)) where
  toFun x a b e := ⟨x.val a b e, mem_familyInvariant_iff_compatibleMaps.1 x.property a b e⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨fun a b e ↦ (y a b e).val,
    mem_familyInvariant_iff_compatibleMaps.2 fun a b e ↦ (y a b e).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {V' : Q → Type t'} [∀ i, AddCommGroup (V' i)] [∀ i, Module k (V' i)]

/-- **Transport of stabilized families**: along an isomorphism `φ : V ≃ V'` of vertex families,
`congr φ x` stabilizes the image of `W` exactly when `x` stabilizes `W`. -/
theorem congr_mem_familyInvariant_iff (φ : ∀ i, V i ≃ₗ[k] V' i)
    (W : ι → ∀ i, Submodule k (V i)) {x : RepresentationSpace k V} :
    congr φ x ∈ familyInvariant (fun l i ↦ (W l i).map (φ i : V i →ₗ[k] V' i)) ↔
      x ∈ familyInvariant W := by
  simp only [mem_familyInvariant, Submodule.mem_map_equiv, congr_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  refine ⟨fun h l a b e v hv ↦ ?_, fun h l a b e v hv ↦ h l a b e _ hv⟩
  simpa using h l a b e (φ a v) (by simpa using hv)

open LinearMap.GeneralLinearGroup in
/-- **`G_V`-equivariance**: `g • x` stabilizes the image of `W` under `g ∈ G_V` exactly when `x`
stabilizes `W`. -/
theorem smul_mem_familyInvariant_iff (g : ∀ i, LinearMap.GeneralLinearGroup k (V i))
    (W : ι → ∀ i, Submodule k (V i)) {x : RepresentationSpace k V} :
    g • x ∈ familyInvariant (fun l i ↦ (W l i).map (g i : V i →ₗ[k] V i)) ↔
      x ∈ familyInvariant W := by
  rw [smul_eq_congr]
  exact congr_mem_familyInvariant_iff (fun i ↦ toLinearEquiv (g i)) W

/-! #### A single graded subspace -/

/-- The points of the representation space **stabilizing a graded subspace** `W` of `V`: those `x`
with `x e (W a) ⊆ W b` for every arrow `e : a ⟶ b`, that is, for which `W` is a
subrepresentation. This is the space `F_W` of Schiffmann (1.13), and the fibre over `W` of the
variety of pairs `(x, W)` of Schiffmann (1.10). -/
def invariant (W : ∀ i, Submodule k (V i)) : Submodule k (RepresentationSpace k V) :=
  familyInvariant fun _ : Unit ↦ W

@[simp]
theorem mem_invariant {W : ∀ i, Submodule k (V i)} {x : RepresentationSpace k V} :
    x ∈ invariant W ↔ ∀ (a b : Q) (e : a ⟶ b), ∀ v ∈ W a, x a b e v ∈ W b := by
  simp [invariant]

/-- The stabilizer of a single graded subspace is the stabilizer of the constant one-member family
on it. -/
theorem invariant_eq_familyInvariant (W : ∀ i, Submodule k (V i)) :
    invariant W = familyInvariant fun _ : Unit ↦ W :=
  (rfl)

/-- The points stabilizing every member of a family `W` of graded subspaces are the intersection
of the stabilizers of the members. -/
theorem familyInvariant_eq_iInf_invariant (W : ι → ∀ i, Submodule k (V i)) :
    familyInvariant W = ⨅ l, invariant (W l) := by
  ext x
  simp

/-- **Transport**: along an isomorphism `φ : V ≃ V'` of vertex families, `congr φ x` stabilizes
the image of `W` exactly when `x` stabilizes `W`. -/
theorem congr_mem_invariant_iff (φ : ∀ i, V i ≃ₗ[k] V' i) (W : ∀ i, Submodule k (V i))
    {x : RepresentationSpace k V} :
    congr φ x ∈ invariant (fun i ↦ (W i).map (φ i : V i →ₗ[k] V' i)) ↔ x ∈ invariant W :=
  congr_mem_familyInvariant_iff φ fun _ : Unit ↦ W

/-- **`G_V`-equivariance**: `g • x` stabilizes the image of `W` under `g ∈ G_V` exactly when `x`
stabilizes `W`. In particular the stabilizer of `W` in `G_V` acts on `F_W`. -/
theorem smul_mem_invariant_iff (g : ∀ i, LinearMap.GeneralLinearGroup k (V i))
    (W : ∀ i, Submodule k (V i)) {x : RepresentationSpace k V} :
    g • x ∈ invariant (fun i ↦ (W i).map (g i : V i →ₗ[k] V i)) ↔ x ∈ invariant W :=
  smul_mem_familyInvariant_iff g fun _ : Unit ↦ W

end FamilyInvariant

/-! ### The dimension of the space of points stabilizing a flag -/

section Finrank

variable {k : Type u} [Field k] {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [∀ i, FiniteDimensional k (V i)]

/-- **The dimension of the space of points stabilizing a flag.** For a finite quiver and an
increasing flag `0 = W 0 ⊆ ⋯ ⊆ W n = V` of graded subspaces, the points of `E_V` stabilizing
every `W l` form a space of dimension
`Σ_(a, b) #(a ⟶ b) · Σ_(l < n) (dim W (l + 1) a - dim W l a) · dim W (l + 1) b`. -/
theorem finrank_familyInvariant {W : ℕ → ∀ i, Submodule k (V i)} (hW : Monotone W)
    (hW0 : W 0 = ⊥) {n : ℕ} (hWn : W n = ⊤) :
    finrank k (familyInvariant W) =
      ∑ a, ∑ b, Fintype.card (a ⟶ b) * ∑ l ∈ range n,
        (finrank k (W (l + 1) a) - finrank k (W l a)) * finrank k (W (l + 1) b) := by
  rw [(familyInvariantEquiv W).finrank_eq]
  simp only [Module.finrank_pi_fintype, sum_const, card_univ, smul_eq_mul]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [Submodule.finrank_iInf_compatibleMaps (fun _ _ h ↦ hW h a) (fun _ _ h ↦ hW h b)
    (by rw [hW0, Pi.bot_apply]) (by rw [hWn, Pi.top_apply])]

end Finrank

end RepresentationSpace

/-! ### Flags of a given type -/

section FlagOfType

variable {n : ℕ}

/-- `W` is a **flag of type** `(c, m)` in the graded space `V`, for a sequence `c : Fin n → Q` of
vertices and multiplicities `m : Fin n → ℕ`: an increasing sequence of graded subspaces from
`W 0 = 0` to `W n = V` whose `l`-th step `W (l + 1) / W l` has dimension `m l` at the vertex `c l`
and vanishes at every other vertex. The definition is meant for finite-dimensional `V i`: dimensions
are taken as `Module.finrank`, which is `0` for a space of infinite dimension. -/
structure IsFlagOfType (W : ℕ → ∀ i, Submodule k (V i)) (c : Fin n → Q) (m : Fin n → ℕ) :
    Prop where
  /-- The flag is increasing. -/
  monotone : Monotone W
  /-- The flag starts at `0`. -/
  apply_zero : W 0 = ⊥
  /-- The flag ends at `V`. -/
  apply_eq_top : W n = ⊤
  /-- The `l`-th step has dimension `m l` at the vertex `c l`. -/
  finrank_succ (l : Fin n) : finrank k (W (l + 1) (c l)) = finrank k (W l (c l)) + m l
  /-- The `l`-th step is trivial away from the vertex `c l`. -/
  apply_succ_of_ne (l : Fin n) (j : Q) : c l ≠ j → W (l + 1) j = W l j

namespace IsFlagOfType

variable {W : ℕ → ∀ i, Submodule k (V i)} {c : Fin n → Q} {m : Fin n → ℕ}

/-- Every term of a flag of type `(c, m)` from the `n`-th on is the whole space. -/
theorem apply_eq_top_of_le (hW : IsFlagOfType W c m) {l : ℕ} (hl : n ≤ l) : W l = ⊤ :=
  top_unique (hW.apply_eq_top ▸ hW.monotone hl)

/-- The dimension of the `l`-th step of a flag of type `(c, m)` at a vertex `j`. -/
theorem finrank_succ_eq_ite [DecidableEq Q] (hW : IsFlagOfType W c m) (l : Fin n) (j : Q) :
    finrank k (W (l + 1) j) = finrank k (W l j) + if c l = j then m l else 0 := by
  split_ifs with h
  · exact h ▸ hW.finrank_succ l
  · rw [hW.apply_succ_of_ne l j h, add_zero]

/-- The dimensions of a flag of type `(c, m)`: `dim (W l j) = Σ m l'` over the `l' < l` with
`c l' = j`. -/
theorem finrank_apply_eq_sum [DecidableEq Q] [Nontrivial k] (hW : IsFlagOfType W c m) (l : ℕ)
    (j : Q) : finrank k (W l j) = ∑ l' : Fin n with l'.val < l ∧ c l' = j, m l' := by
  -- First the terms up to the `n`-th, by induction.
  have key (l : ℕ) (hl : l ≤ n) :
      finrank k (W l j) = ∑ l' : Fin n with l'.val < l ∧ c l' = j, m l' := by
    induction l with
    | zero =>
      rw [hW.apply_zero, Pi.bot_apply, finrank_zero_of_subsingleton]
      simp
    | succ l ih =>
      have hln : l < n := hl
      have hstep := hW.finrank_succ_eq_ite ⟨l, hln⟩ j
      dsimp only at hstep
      rw [hstep, ih hln.le, sum_filter, sum_filter]
      -- The new step contributes the single term `l' = l`.
      rw [← Fintype.sum_ite_eq' (⟨l, hln⟩ : Fin n) fun l' ↦ if c l' = j then m l' else 0,
        ← sum_add_distrib]
      refine sum_congr rfl fun l' _ ↦ ?_
      by_cases h : l' = ⟨l, hln⟩
      · subst h
        simp
      · have h' : (l' : ℕ) ≠ l := fun h'' ↦ h (Fin.ext h'')
        simp only [h, ↓reduceIte, add_zero]
        congr 1
        exact propext (and_congr_left' (by constructor <;> intro <;> omega))
  -- From the `n`-th term on, the flag is the whole space and every step has been counted.
  rcases le_total l n with hl | hl
  · exact key l hl
  · rw [show W l j = W n j by rw [hW.apply_eq_top_of_le hl, hW.apply_eq_top], key n le_rfl]
    refine sum_congr (filter_congr fun (l' : Fin n) _ ↦ ?_) fun _ _ ↦ rfl
    have := l'.isLt
    exact and_congr_left' (by constructor <;> intro <;> omega)

/-- **The dimension vector of a flag type**: if `V` carries a flag of type `(c, m)`, then
`dim V j = Σ_(c l = j) m l`, so `V` has dimension vector `Σ_l m l · α_(c l)`. -/
theorem finrank_eq_sum [DecidableEq Q] [Nontrivial k] (hW : IsFlagOfType W c m) (j : Q) :
    finrank k (V j) = ∑ l : Fin n with c l = j, m l := by
  rw [← finrank_top k (V j), ← show W n j = ⊤ by rw [hW.apply_eq_top, Pi.top_apply],
    hW.finrank_apply_eq_sum n]
  exact sum_congr (filter_congr fun (l : Fin n) _ ↦ by simp [l.isLt]) fun _ _ ↦ rfl

variable {V' : Q → Type t'} [∀ i, AddCommGroup (V' i)] [∀ i, Module k (V' i)]

/-- The image of a flag of type `(c, m)` under an isomorphism of vertex families is a flag of the
same type. With `RepresentationSpace.smul_mem_familyInvariant_iff`, this is the action of `G_V`
on the pairs `(x, W)` of a flag `W` of type `(c, m)` and a point `x` stabilizing it. -/
theorem map (hW : IsFlagOfType W c m) (φ : ∀ i, V i ≃ₗ[k] V' i) :
    IsFlagOfType (fun l i ↦ (W l i).map (φ i : V i →ₗ[k] V' i)) c m where
  monotone _ _ h i := Submodule.map_mono (hW.monotone h i)
  apply_zero := funext fun i ↦ by simp [hW.apply_zero]
  apply_eq_top := funext fun i ↦ by simp [hW.apply_eq_top]
  finrank_succ l := by simp only [LinearEquiv.finrank_map_eq, hW.finrank_succ]
  apply_succ_of_ne l j h := by simp only [hW.apply_succ_of_ne l j h]

section Quiver

variable [Quiver.{w} Q]

/-- **A point stabilizing a flag lowers it by one step.** For a quiver without loops, a point
stabilizing a flag of type `(c, m)` maps `W l a` into `W (l - 1) b` along every arrow
`e : a ⟶ b`: the step from `W (l - 1)` to `W l` lives at the single vertex `c (l - 1)` (for
`0 < l ≤ n`), and no arrow starts and ends there. -/
theorem apply_mem_pred [∀ a : Q, IsEmpty (a ⟶ a)] (hW : IsFlagOfType W c m)
    {x : RepresentationSpace k V} (hx : x ∈ RepresentationSpace.familyInvariant W) {l : ℕ}
    {a b : Q} (e : a ⟶ b) {v : V a} (hv : v ∈ W l a) : x a b e v ∈ W (l - 1) b := by
  obtain _ | l := l
  · rw [hW.apply_zero, Pi.bot_apply] at hv
    rw [(Submodule.mem_bot k).1 hv, map_zero]
    exact zero_mem _
  rcases lt_or_ge l n with hln | hln
  · have hsucc (j : Q) (hj : c ⟨l, hln⟩ ≠ j) : W (l + 1) j = W l j :=
      hW.apply_succ_of_ne _ j hj
    by_cases hc : c ⟨l, hln⟩ = a
    · have hb : c ⟨l, hln⟩ ≠ b := by
        rintro rfl
        subst hc
        exact isEmptyElim e
      rw [Nat.add_sub_cancel, ← hsucc b hb]
      exact RepresentationSpace.mem_familyInvariant.1 hx (l + 1) a b e v hv
    · rw [hsucc a hc] at hv
      exact RepresentationSpace.mem_familyInvariant.1 hx l a b e v hv
  · rw [Nat.add_sub_cancel, hW.apply_eq_top_of_le hln, Pi.top_apply]
    exact Submodule.mem_top

/-- Along a path `p : a ⟶ ⋯ ⟶ b` of a quiver without loops, a point stabilizing a flag of type
`(c, m)` maps `W l a` into `W (l - p.length) b`. -/
theorem pathMap_mem [∀ a : Q, IsEmpty (a ⟶ a)] (hW : IsFlagOfType W c m)
    {x : RepresentationSpace k V} (hx : x ∈ RepresentationSpace.familyInvariant W) {a b : Q}
    (p : Quiver.Path a b) {l : ℕ} {v : V a} (hv : v ∈ W l a) :
    x.pathMap p v ∈ W (l - p.length) b := by
  induction p with
  | nil => simpa using hv
  | cons p e ih =>
    simpa [Quiver.Path.length_cons, Nat.sub_add_eq] using hW.apply_mem_pred hx e ih

/-- **Points stabilizing a flag are nilpotent.** For a quiver without loops, a point stabilizing a
flag of some type maps each `W (l + 1)` into `W l`, so every path of length at least `n` acts by
zero. Hence Lusztig's map `π_(c,m)` takes values in the nilpotent locus. -/
theorem mem_nilpotentLocus [∀ a : Q, IsEmpty (a ⟶ a)] (hW : IsFlagOfType W c m)
    {x : RepresentationSpace k V} (hx : x ∈ RepresentationSpace.familyInvariant W) :
    x ∈ RepresentationSpace.nilpotentLocus k V := by
  refine RepresentationSpace.mem_nilpotentLocus_iff.2 ⟨n, fun a b p hp ↦ LinearMap.ext fun v ↦ ?_⟩
  have hv := hW.pathMap_mem hx p (l := n) (v := v)
    (by rw [hW.apply_eq_top, Pi.top_apply]; exact Submodule.mem_top)
  rwa [Nat.sub_eq_zero_of_le hp, hW.apply_zero, Pi.bot_apply, Submodule.mem_bot] at hv

variable {k : Type u} [Field k] {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [∀ i, FiniteDimensional k (V i)] [DecidableEq Q]
  {W : ℕ → ∀ i, Submodule k (V i)}

/-- **The fibre of `\tilde F_(c,m)` over a flag of type `(c, m)`.** For a finite quiver, the
points of `E_V` stabilizing a flag of type `(c, m)` form a space of dimension
`Σ_(a, b) #(a ⟶ b) · Σ m l · m l'`, the inner sum over the pairs `(l', l)` with `l' ≤ l`,
`c l = a` and `c l' = b`. -/
theorem finrank_familyInvariant (hW : IsFlagOfType W c m) :
    finrank k (RepresentationSpace.familyInvariant W) =
      ∑ a, ∑ b, Fintype.card (a ⟶ b) *
        ∑ p : Fin n × Fin n with p.1 ≤ p.2 ∧ c p.2 = a ∧ c p.1 = b, m p.2 * m p.1 := by
  rw [RepresentationSpace.finrank_familyInvariant hW.monotone hW.apply_zero hW.apply_eq_top]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ congrArg _ ?_
  rw [← Fin.sum_univ_eq_sum_range (fun l : ℕ ↦
      (finrank k (W (l + 1) a) - finrank k (W l a)) * finrank k (W (l + 1) b)),
    sum_filter, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [hW.finrank_succ_eq_ite l a, Nat.add_sub_cancel_left,
    hW.finrank_apply_eq_sum (l + 1) b, sum_filter, mul_sum]
  refine sum_congr rfl fun l' _ ↦ ?_
  by_cases hle : l' ≤ l
  · have hlt : (l' : ℕ) < l + 1 := Nat.lt_succ_of_le hle
    by_cases ha : c l = a <;> by_cases hb : c l' = b <;> simp [ha, hb, hle, hlt]
  · have hlt : ¬(l' : ℕ) < l + 1 := fun h ↦ hle (Nat.le_of_lt_succ h)
    simp [hle, hlt]

/-- **The fibre of `\tilde F_c` over a complete flag of type `c`** (Varagnolo–Vasserot §1.1).
For a finite quiver without loops, the points of `E_V` stabilizing a complete flag of type `c`, with
every step one-dimensional, form a space of dimension
`Σ_(a, b) #(a ⟶ b) · #{(l', l) | l' < l, c l = a, c l' = b}`. -/
theorem finrank_familyInvariant_one [∀ a : Q, IsEmpty (a ⟶ a)] (hW : IsFlagOfType W c 1) :
    finrank k (RepresentationSpace.familyInvariant W) =
      ∑ a, ∑ b,
        Fintype.card (a ⟶ b) * #{p : Fin n × Fin n | p.1 < p.2 ∧ c p.2 = a ∧ c p.1 = b} := by
  rw [hW.finrank_familyInvariant]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  rcases eq_or_ne a b with rfl | hab
  · simp
  · simp only [Pi.one_apply, mul_one, sum_const, smul_eq_mul]
    congr 2
    refine filter_congr fun p _ ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨lt_of_le_of_ne h1 fun h ↦ hab ?_, h2, h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1.le, h2, h3⟩⟩
    rw [← h2, ← h3, h]

end Quiver

end IsFlagOfType

end FlagOfType

end TauCeti
