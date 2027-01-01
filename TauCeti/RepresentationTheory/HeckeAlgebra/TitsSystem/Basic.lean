/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TitsSystem.Bruhat.Index
public import TauCeti.RepresentationTheory.HeckeAlgebra.HeckeRing
import TauCeti.Algebra.Group.Subgroup.Conjugates
import TauCeti.GroupTheory.Commensurable
import TauCeti.GroupTheory.Coxeter.Length
import TauCeti.GroupTheory.Coxeter.Matsumoto

/-!
# The Hecke algebra of a Tits system

Let `(B, N)` be a Tits system in a group `G` with Weyl group `W`, simple reflections `S` and length
function `ℓ`, and suppose that `G` commensurates `B`, as it does for an Iwahori subgroup of a
reductive group over a local field or for a Borel subgroup of a finite group of Lie type. This file
describes the algebra of Hecke functions of `(G, B)` over a commutative semiring `A`, that is, of
the functions on `G` supported on finitely many left cosets of `B` and invariant under `B` on both
sides, with convolution as product.

By the Bruhat decomposition, the indicator functions `T_w` of the cells `B w B`, for `w ∈ W`, are a
basis of this algebra. They multiply as follows, where `q_w = [B w B : B]` is the number of left
cosets of `B` in `B w B` (`TauCeti.TitsSystem.cellIndex`), a positive number:

* `T_u * T_v = T_(u v)` if `ℓ (u v) = ℓ u + ℓ v`;
* `T_s * T_s = (q_s - 1) T_s + q_s` for `s ∈ S`, where `q_s - 1` is a natural number.

The first rule holds because the product of the two cells is exact
(`TauCeti.TitsSystem.isExactMul_of_wordLength_mul`), the second because `(B s B)² = B ∪ B s B`. No
relation between the numbers `q_s` for different `s` is assumed. That these rules present the
algebra is proved in `TauCeti.RepresentationTheory.HeckeAlgebra.TitsSystem.Presentation`.

Now let `A` be a commutative ring. Then the second rule is the factored relation
`(T_s - q_s) * (T_s + 1) = 0`, and `T_w` is invertible if and only if `q_w` is invertible in `A`.
Over a semiring this criterion can fail, since the inverse of `T_s` has the coefficient `q_s⁻¹ - 1`
at `1`.

## Main definitions

* `TauCeti.TitsSystem.heckeT`: the indicator function `T_w` of the cell of `w`.
* `TauCeti.TitsSystem.heckeBasis`: the basis `T_w`, indexed by the Weyl group.

## Main results

* `TauCeti.TitsSystem.isHeckeTriple_of_cellIndex_ne_zero`: if the cells of the simple reflections
  consist of finitely many left cosets, then `G` commensurates `B`.
* `TauCeti.TitsSystem.heckeT_mul_heckeT`: the product `T_u * T_v` when lengths add.
* `TauCeti.TitsSystem.heckeT_simple_mul_self`: the quadratic relation, with
  `TauCeti.TitsSystem.heckeT_simple_sub_mul_add_one` its factored form over a commutative ring.
* `TauCeti.TitsSystem.heckeT_simple_mul_of_lt`, `TauCeti.TitsSystem.heckeT_simple_mul_of_gt`: the
  products `T_s * T_w`, with the mirror statements `TauCeti.TitsSystem.heckeT_mul_simple_of_lt` and
  `TauCeti.TitsSystem.heckeT_mul_simple_of_gt`.
* `TauCeti.TitsSystem.deg_heckeT`: over a commutative ring, the degree of `T_w` is `q_w`.
* `TauCeti.TitsSystem.isUnit_heckeT_iff`: over a commutative ring, `T_w` is invertible if and only
  if `q_w` is invertible.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings of
  p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §3.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Chapter IV, §2, Exercises 22--24.
* The multiplication rules follow those of the elements `CoxeterMatrix.HeckeAlgebra.Tw` of the
  Iwahori–Hecke algebra of a Coxeter group in `TauCeti.GroupTheory.Coxeter.Hecke.Basic`
  (`CoxeterMatrix.HeckeAlgebra.Tw_mul_Tw`, `CoxeterMatrix.HeckeAlgebra.T_mul_Tw_of_isLeftDescent`
  and its companions).
-/

public section

noncomputable section

open DoubleCoset Subgroup.HeckeFunctionAlgebra
open scoped Pointwise HeckeCosetModule

namespace TauCeti.TitsSystem

variable {G : Type*} [Group G] (T : TitsSystem G)

local prefix:100 "ℓ " => T.simpleGenerators.wordLength

/-! ### Commensurability -/

/-- **Commensurability from the simple reflections.** If the cell of every simple reflection
contains finitely many left cosets of `B`, then `G` commensurates `B`, so the Hecke algebra of
`(G, B)` is defined. -/
theorem isHeckeTriple_of_cellIndex_ne_zero (h : ∀ s ∈ T.simple, T.cellIndex s ≠ 0) :
    IsHeckeTriple (⊤ : Submonoid G) T.subgroupB T.subgroupB := by
  have hcell (w : T.WeylGroup) : T.cellIndex w ≠ 0 := by
    obtain ⟨ω, hω, rfl⟩ := T.coxeterSystem.exists_isReduced w
    rw [T.cellIndex_wordProd hω]
    refine List.prod_ne_zero fun h0 ↦ ?_
    obtain ⟨s, -, hs⟩ := List.mem_map.mp h0
    exact h s s.property hs
  have hfin (g : G) : (ConjAct.toConjAct g • T.subgroupB).relIndex T.subgroupB ≠ 0 := by
    obtain ⟨w, hw, -⟩ := T.existsUnique_mem_bruhatCell g
    exact T.cellIndex_eq_relIndex hw ▸ hcell w
  refine .of_diagonal le_top ?_
  rw [Subgroup.Commensurable.commensurator_eq_top_iff.mpr fun g ↦ ?_, Subgroup.top_toSubmonoid]
  exact Subgroup.toConjAct_smul_eq_mulAut_conj_smul g T.subgroupB ▸ ⟨hfin g⟩

variable [IsHeckeTriple (⊤ : Submonoid G) T.subgroupB T.subgroupB]

/-- If `G` commensurates `B`, every Bruhat cell contains finitely many left cosets, and so their
number `q_w` is positive. -/
@[simp]
theorem cellIndex_pos (w : T.WeylGroup) : 0 < T.cellIndex w := by
  obtain ⟨n, -, hn⟩ := T.exists_mem_bruhatCell w
  rw [T.cellIndex_eq_relIndex hn]
  exact Nat.pos_of_ne_zero Subgroup.relIndex_ne_zero

/-! ### The basis of Bruhat cells -/

section Semiring

variable (A : Type*) [CommSemiring A]

/-- The element `T_w` of the Hecke algebra of `(G, B)`: the indicator function of the Bruhat cell
`B w B`. -/
def heckeT (w : T.WeylGroup) : T.subgroupB.HeckeFunctionAlgebra A :=
  indicatorDoubleCoset T.subgroupB A (w.out : G)

variable {A} in
/-- `T_w` is the indicator of the double coset of any element of the Bruhat cell of `w`. -/
theorem heckeT_eq_indicatorDoubleCoset {w : T.WeylGroup} {g : G} (hg : g ∈ T.bruhatCell w) :
    T.heckeT A w = indicatorDoubleCoset T.subgroupB A g := by
  have h := T.coe_mem_bruhatCell_mk w.out
  rw [QuotientGroup.out_eq'] at h
  ext x
  rw [heckeT, coe_indicatorDoubleCoset, coe_indicatorDoubleCoset, ← T.bruhatCell_eq_doubleCoset h,
    ← T.bruhatCell_eq_doubleCoset hg]

/-- `T_w` is the indicator function of the Bruhat cell of `w`. -/
@[simp]
theorem coe_heckeT (w : T.WeylGroup) : ⇑(T.heckeT A w) = (T.bruhatCell w).indicator 1 := by
  obtain ⟨n, -, hn⟩ := T.exists_mem_bruhatCell w
  rw [T.heckeT_eq_indicatorDoubleCoset hn, coe_indicatorDoubleCoset, T.bruhatCell_eq_doubleCoset hn]

/-- `T_1` is the unit of the Hecke algebra. -/
@[simp]
theorem heckeT_one : T.heckeT A 1 = 1 := by
  ext x
  rw [coe_heckeT, bruhatCell_one, Subgroup.HeckeFunctionAlgebra.coe_one]

variable {T} in
/-- The value of `T_w` on the Bruhat cell of `v` is `1` if `w = v` and `0` otherwise. -/
theorem heckeT_apply_of_mem [DecidableEq T.WeylGroup] {w v : T.WeylGroup} {g : G}
    (hg : g ∈ T.bruhatCell v) : T.heckeT A w g = if w = v then 1 else 0 := by
  have hwv : g ∈ T.bruhatCell w ↔ w = v :=
    ⟨fun h ↦ T.eq_of_mem_bruhatCell_of_mem h hg, fun h ↦ h ▸ hg⟩
  classical
  simp only [coe_heckeT, Set.indicator_apply, Pi.one_apply, hwv]

private theorem linearCombination_heckeT_apply (c : T.WeylGroup →₀ A) {v : T.WeylGroup} {g : G}
    (hg : g ∈ T.bruhatCell v) : Finsupp.linearCombination A (T.heckeT A) c g = c v := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp [hc, hd]
  | single w a => simp [-coe_heckeT, heckeT_apply_of_mem A hg, Finsupp.single_apply, eq_comm]

private theorem linearCombination_heckeT_bijective :
    Function.Bijective (Finsupp.linearCombination A (T.heckeT A)) := by
  refine ⟨fun c d h ↦ Finsupp.ext fun w ↦ ?_, fun f ↦ ?_⟩
  · obtain ⟨n, -, hn⟩ := T.exists_mem_bruhatCell w
    rw [← T.linearCombination_heckeT_apply A c hn, h, T.linearCombination_heckeT_apply A d hn]
  · have hmem : f ∈ Submodule.span A (Set.range (T.heckeT A)) := by
      rw [eq_finsum_smul_indicatorDoubleCoset f]
      refine finsum_induction (· ∈ Submodule.span A (Set.range (T.heckeT A)))
        (zero_mem _) (fun _ _ ↦ add_mem) fun d ↦ Submodule.smul_mem _ _ ?_
      obtain ⟨w, hw, -⟩ := T.existsUnique_mem_bruhatCell d.out
      exact Submodule.subset_span ⟨w, T.heckeT_eq_indicatorDoubleCoset hw⟩
    exact Finsupp.mem_span_range_iff_exists_finsupp.mp hmem

/-- **The basis of the Hecke algebra of a Tits system.** The indicator functions `T_w` of the Bruhat
cells are a basis of the Hecke algebra of `(G, B)` over every commutative semiring. The coordinate
of a Hecke function at `w` is its value on `B w B`. -/
def heckeBasis : Module.Basis T.WeylGroup A (T.subgroupB.HeckeFunctionAlgebra A) :=
  .ofRepr (LinearEquiv.ofBijective _ (T.linearCombination_heckeT_bijective A)).symm

/-- The basis vector at `w` is the indicator function `T_w`. -/
@[simp]
theorem heckeBasis_apply (w : T.WeylGroup) : T.heckeBasis A w = T.heckeT A w := by
  rw [heckeBasis, Module.Basis.coe_ofRepr, LinearEquiv.symm_symm]
  exact (Finsupp.linearCombination_single A 1 w).trans (one_smul A _)

/-- The coordinate of a Hecke function at `w` is its value on the Bruhat cell of `w`. -/
theorem heckeBasis_repr_apply (f : T.subgroupB.HeckeFunctionAlgebra A) {w : T.WeylGroup} {g : G}
    (hg : g ∈ T.bruhatCell w) : (T.heckeBasis A).repr f w = f g := by
  rw [← T.linearCombination_heckeT_apply A _ hg]
  conv_rhs => rw [← (T.heckeBasis A).linearCombination_repr f]
  rw [funext (T.heckeBasis_apply A)]

/-- The coordinates of `T_w` are `1` at `w` and `0` elsewhere. -/
@[simp]
theorem heckeBasis_repr_heckeT (w : T.WeylGroup) :
    (T.heckeBasis A).repr (T.heckeT A w) = Finsupp.single w 1 := by
  rw [← heckeBasis_apply, Module.Basis.repr_self]

/-- The coordinates of the unit are `1` at the identity and `0` elsewhere. -/
@[simp]
theorem heckeBasis_repr_one : (T.heckeBasis A).repr 1 = Finsupp.single 1 1 := by
  rw [← heckeT_one, heckeBasis_repr_heckeT]

/-! ### Products of Bruhat cells -/

variable {T} in
/-- **Length additivity.** If `ℓ (u v) = ℓ u + ℓ v`, then `T_u * T_v = T_(u v)`. -/
theorem heckeT_mul_heckeT {u v : T.WeylGroup} (h : ℓ (u * v) = ℓ u + ℓ v) :
    T.heckeT A u * T.heckeT A v = T.heckeT A (u * v) := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective v
  rw [T.heckeT_eq_indicatorDoubleCoset (T.coe_mem_bruhatCell_mk n),
    T.heckeT_eq_indicatorDoubleCoset (T.coe_mem_bruhatCell_mk m),
    ← QuotientGroup.mk_mul, T.heckeT_eq_indicatorDoubleCoset (T.coe_mem_bruhatCell_mk (n * m))]
  exact indicatorDoubleCoset_mul_indicatorDoubleCoset_of_isExactMul
    (T.isExactMul_of_wordLength_mul h)

variable {T} in
/-- **Left multiplication, length increase.** If `ℓ w < ℓ (s w)`, then `T_s * T_w = T_(s w)`. -/
theorem heckeT_simple_mul_of_lt {s : T.WeylGroup} (hs : s ∈ T.simple) {w : T.WeylGroup}
    (h : ℓ w < ℓ (s * w)) : T.heckeT A s * T.heckeT A w = T.heckeT A (s * w) :=
  heckeT_mul_heckeT A (by
    have := T.wordLength_simple_mul_le hs w
    rw [T.wordLength_simple hs]
    omega)

variable {T} in
/-- **Right multiplication, length increase.** If `ℓ w < ℓ (w s)`, then `T_w * T_s = T_(w s)`. -/
theorem heckeT_mul_simple_of_lt {s : T.WeylGroup} (hs : s ∈ T.simple) {w : T.WeylGroup}
    (h : ℓ w < ℓ (w * s)) : T.heckeT A w * T.heckeT A s = T.heckeT A (w * s) :=
  heckeT_mul_heckeT A (by
    have := T.wordLength_mul_simple_le w hs
    rw [T.wordLength_simple hs]
    omega)

/-- `T_w` is the product of the `T_s` along every reduced expression of `w`. -/
theorem heckeT_wordProd {ω : List T.simple} (hω : T.coxeterSystem.IsReduced ω) :
    T.heckeT A (T.coxeterSystem.wordProd ω) = (ω.map fun s : T.simple ↦ T.heckeT A s).prod := by
  simpa only [coxeterSystem_simple] using hω.map_wordProd_eq_prod_map (T.heckeT_one A)
    fun _ _ h ↦ (heckeT_mul_heckeT A (by simpa only [coxeterSystem_length] using h)).symm

/-- The elements `T_s` satisfy the braid relations of the Weyl group. -/
theorem heckeT_braid (s t : T.simple) :
    ((CoxeterSystem.braidWord T.coxeterMatrix s t).map fun r : T.simple ↦ T.heckeT A r).prod =
      ((CoxeterSystem.braidWord T.coxeterMatrix t s).map fun r : T.simple ↦ T.heckeT A r).prod := by
  rw [← T.heckeT_wordProd A (T.coxeterSystem.isReduced_braidWord s t),
    ← T.heckeT_wordProd A (T.coxeterSystem.isReduced_braidWord t s),
    T.coxeterSystem.wordProd_braidWord_eq]

/-! ### The quadratic relation -/

/-- **The quadratic relation.** For a simple reflection `s`,
`T_s * T_s = (q_s - 1) T_s + q_s`, where `q_s = [B s B : B]`. The coefficient `q_s - 1` is a natural
number. Over a ring it is the difference of `q_s` and `1`, by `Nat.cast_pred`. -/
@[simp]
theorem heckeT_simple_mul_self {s : T.WeylGroup} (hs : s ∈ T.simple) :
    T.heckeT A s * T.heckeT A s =
      ((T.cellIndex s - 1 : ℕ) : A) • T.heckeT A s + algebraMap A _ (T.cellIndex s : A) := by
  obtain ⟨n, -, hn⟩ := T.exists_mem_bruhatCell s
  have hsq : doubleCoset (n : G) T.subgroupB T.subgroupB ^ 2 ⊆
      (T.subgroupB : Set G) ∪ doubleCoset (n : G) T.subgroupB T.subgroupB := by
    rw [← T.bruhatCell_eq_doubleCoset hn, sq, T.bruhatCell_mul_self_eq_union_of_mem_simple hs,
      T.bruhatCell_one]
  rw [T.heckeT_eq_indicatorDoubleCoset hn, ← sq, sq_indicatorDoubleCoset _ _ _ hsq,
    ← T.cellIndex_eq_relIndex hn, Algebra.algebraMap_eq_smul_one, Nat.cast_smul_eq_nsmul,
    Nat.cast_smul_eq_nsmul]

variable {T} in
/-- **Left multiplication, length decrease.** If `ℓ (s w) < ℓ w`, then
`T_s * T_w = (q_s - 1) T_w + q_s T_(s w)`. -/
theorem heckeT_simple_mul_of_gt {s : T.WeylGroup} (hs : s ∈ T.simple) {w : T.WeylGroup}
    (h : ℓ (s * w) < ℓ w) :
    T.heckeT A s * T.heckeT A w =
      ((T.cellIndex s - 1 : ℕ) : A) • T.heckeT A w +
        (T.cellIndex s : A) • T.heckeT A (s * w) := by
  have hw : T.heckeT A s * T.heckeT A (s * w) = T.heckeT A w := by
    rw [heckeT_simple_mul_of_lt A hs (by rwa [T.simple_mul_simple_cancel_left hs]),
      T.simple_mul_simple_cancel_left hs]
  rw [← hw, ← mul_assoc, T.heckeT_simple_mul_self A hs, add_mul, smul_mul_assoc, hw,
    ← Algebra.smul_def]

variable {T} in
/-- **Right multiplication, length decrease.** If `ℓ (w s) < ℓ w`, then
`T_w * T_s = (q_s - 1) T_w + q_s T_(w s)`. -/
theorem heckeT_mul_simple_of_gt {s : T.WeylGroup} (hs : s ∈ T.simple) {w : T.WeylGroup}
    (h : ℓ (w * s) < ℓ w) :
    T.heckeT A w * T.heckeT A s =
      ((T.cellIndex s - 1 : ℕ) : A) • T.heckeT A w +
        (T.cellIndex s : A) • T.heckeT A (w * s) := by
  have hw : T.heckeT A (w * s) * T.heckeT A s = T.heckeT A w := by
    rw [heckeT_mul_simple_of_lt A hs (by rwa [T.simple_mul_simple_cancel_right w hs]),
      T.simple_mul_simple_cancel_right w hs]
  rw [← hw, mul_assoc, T.heckeT_simple_mul_self A hs, mul_add, mul_smul_comm, hw,
    ← Algebra.commutes, ← Algebra.smul_def]

end Semiring

/-! ### The factored quadratic relation, the degree and invertibility -/

section Ring

variable (A : Type*) [CommRing A]

/-- **The quadratic relation, factored**: `(T_s - q_s) * (T_s + 1) = 0` for a simple reflection
`s`, over a commutative ring. -/
theorem heckeT_simple_sub_mul_add_one {s : T.WeylGroup} (hs : s ∈ T.simple) :
    (T.heckeT A s - algebraMap A _ (T.cellIndex s : A)) * (T.heckeT A s + 1) = 0 := by
  rw [sub_mul, mul_add, T.heckeT_simple_mul_self A hs, Nat.cast_pred (T.cellIndex_pos s)]
  simp only [sub_smul, one_smul, mul_add, mul_one, ← Algebra.smul_def]
  abel

/-- The degree of `T_w` is the number `q_w` of left cosets in the cell of `w`. -/
@[simp]
theorem deg_heckeT (w : T.WeylGroup) : deg T.subgroupB A (T.heckeT A w) = T.cellIndex w := by
  obtain ⟨n, -, hn⟩ := T.exists_mem_bruhatCell w
  simp [T.heckeT_eq_indicatorDoubleCoset hn, T.cellIndex_eq_relIndex hn]

/-- **Invertibility.** The element `T_w` is invertible if and only if the number `q_w` of cosets in
the cell of `w` is invertible in the coefficient ring. -/
theorem isUnit_heckeT_iff {w : T.WeylGroup} :
    IsUnit (T.heckeT A w) ↔ IsUnit (T.cellIndex w : A) := by
  refine ⟨fun h ↦ T.deg_heckeT A w ▸ h.map (deg T.subgroupB A), fun h ↦ ?_⟩
  obtain ⟨ω, hω, rfl⟩ := T.coxeterSystem.exists_isReduced w
  rw [T.heckeT_wordProd A hω]
  rw [T.cellIndex_wordProd hω, Nat.cast_list_prod, List.prod_isUnit_iff] at h
  refine List.prod_isUnit fun x hx ↦ ?_
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  have hq := h _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨s, hs, rfl⟩, rfl⟩)
  have hmul : T.heckeT A s * (T.heckeT A s - algebraMap A _ ((T.cellIndex s : A) - 1)) =
      algebraMap A _ (T.cellIndex s : A) := by
    rw [mul_sub, T.heckeT_simple_mul_self A s.property, Nat.cast_pred (T.cellIndex_pos _),
      ← Algebra.commutes, ← Algebra.smul_def, add_sub_cancel_left]
  have hcomm : Commute (T.heckeT A s) (T.heckeT A s - algebraMap A _ ((T.cellIndex s : A) - 1)) :=
    (Commute.refl _).sub_right (Algebra.commutes _ _).symm
  exact (hcomm.isUnit_mul_iff.mp (hmul ▸ hq.map (algebraMap A _))).1

end Ring

end TauCeti.TitsSystem
