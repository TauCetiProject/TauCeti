/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Monomial.ReturnQuiver
public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Basic
import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Kernel
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.Combinatorics.Quiver.Path.Factor
import TauCeti.RingTheory.Ideal.Maps

/-!
# Admissibility of the return-quiver relations

The map `IsMonomialIdeal.returnQuiverHom` sends the return arrow of a maximal surviving
path to its dual basis vector. Its kernel is admissible exactly when the original monomial
ideal is admissible. Thus the enlarged quiver gives a bound quiver presentation of the
trivial extension whenever the original relations are admissible and the quotient is
module-finite.

The two bounds hold separately. All paths of length `n` vanish in the original quotient
if and only if all paths of length `n + 1` vanish under the return-quiver map. A maximal
path followed by its return arrow accounts for the shift. Evaluating the dual component
on each maximal path recovers the coefficient of its return arrow. Thus no relation can
involve a return arrow as a term of length one.

For the return-quiver map see E. L. Green and S. Schroll, *Almost gentle algebras and their
trivial extensions*, [proof of Theorem 4.3](https://arxiv.org/abs/1603.03587).
-/

public section

open scoped TauCeti.DualBimodule
open TrivSqZeroExt Module
open _root_.Quiver

namespace TauCeti.PathAlgebra.IsMonomialIdeal

open ReturnQuiver

universe u v w

variable {k : Type w} {Q : Type u} [Quiver.{v} Q] [Finite Q] [CommRing k]
  {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided] (h : IsMonomialIdeal I)

local notation "P" => pathAlgebra k (ReturnQuiver I)
local notation "π" => Ideal.Quotient.mk I
local notation "Φ" => h.returnQuiverHom
local notation "ι" => mapAlgHom k (of I) (of_obj_bijective I)
local notation "A" => pathAlgebra k Q ⧸ I
local notation "K" => RingHom.ker (h.returnQuiverHom : P →+* TrivSqZeroExt A (Dual k A))

/-! ## The power bound -/

private theorem exists_fst_eq_mk {i j : ReturnQuiver I} (p : Path i j) :
    ∃ x ∈ pathSpan k Q p.length, (Φ (ofPath ⟨i, j, p⟩)).fst = π x := by
  let f := (fstHom k A (Dual k A)).comp Φ
  have ha : ∀ (u v : ReturnQuiver I) (a : u ⟶ v), f (ofArrow a) ∈ (arrowIdeal k Q).map π := by
    intro u v a
    simp only [f, AlgHom.comp_apply, fstHom_apply, ofArrow_eq_ofPath]
    cases a with
    | old b =>
      rw [h.returnQuiverHom_ofPath_toPath_old, fst_inl, ← ofArrow_eq_ofPath]
      exact Ideal.mem_map_of_mem π (ofArrow_mem_arrowIdeal b)
    | back m hm =>
      rw [h.returnQuiverHom_ofPath_toPath_back, fst_inr]
      exact Ideal.zero_mem _
  have hp := Ideal.mem_comap.mp (f.arrowIdeal_pow_le_comap _ ha p.length
    (ofPath_mem_arrowIdeal_pow ⟨i, j, p⟩))
  have hm := Ideal.pow_map_le_map_pow_of_surjective (f := π) Ideal.Quotient.mk_surjective
    (arrowIdeal k Q) p.length hp
  obtain ⟨x, hx, he⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp hm
  refine ⟨x, mem_arrowIdeal_pow.mp hx, ?_⟩
  simpa only [AlgHom.coe_toRingHom, f, AlgHom.comp_apply, fstHom_apply] using he.symm

-- A nonzero dual evaluation requires a surviving product with one old arrow for
-- each step of the enlarged path except its return arrow.
private theorem snd_eq_zero_of_mul_mem {i j : ReturnQuiver I} (p : Path i j)
    (x : pathAlgebra k Q)
    (hx : ∀ (a b : ℕ) (u v : pathAlgebra k Q), u ∈ pathSpan k Q a → v ∈ pathSpan k Q b →
      a + b + 1 = p.length → u * x * v ∈ I) :
    (Φ (ofPath ⟨i, j, p⟩)).snd (π x) = 0 := by
  induction p generalizing x with
  | nil => simp only [← vertexIdempotent_eq_ofPath, h.returnQuiverHom_vertexIdempotent,
      snd_inl, LinearMap.zero_apply]
  | cons p e ih =>
    rw [← ofArrow_mul_ofPath, map_mul, snd_mul_linearMap_apply, ofArrow_eq_ofPath]
    cases e with
    | old f =>
      simp only [h.returnQuiverHom_ofPath_toPath_old, fst_inl, snd_inl, LinearMap.zero_apply,
        add_zero, ← map_mul]
      apply ih
      intro a b u v hu hv he
      rw [← mul_assoc, mul_assoc (u * x)]
      exact hx a (1 + b) u _ hu (mul_mem_pathSpan (ofPath_mem_pathSpan (by simp)) hv)
        (by rw [Path.length_cons]; omega)
    | back m hm =>
      obtain ⟨y, hy, he⟩ := h.exists_fst_eq_mk p
      have hyx : y * x ∈ I := by
        simpa using hx p.length 0 y 1 hy (mem_pathSpan_zero _) (by simp)
      simp only [h.returnQuiverHom_ofPath_toPath_back, fst_inr, mul_zero, map_zero, zero_add,
        he, ← map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hyx]

private theorem returnQuiverHom_ofPath_eq_zero {n : ℕ} (hn : arrowIdeal k Q ^ n ≤ I)
    {i j : ReturnQuiver I} (p : Path i j) (hp : n < p.length) :
    Φ (ofPath ⟨i, j, p⟩) = 0 := by
  apply TrivSqZeroExt.ext
  · obtain ⟨y, hy, he⟩ := h.exists_fst_eq_mk p
    rw [he, fst_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact hn (mem_arrowIdeal_pow.mpr (pathSpan_le_pathSpan hp.le hy))
  · rw [snd_zero]
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    apply h.snd_eq_zero_of_mul_mem
    intro a b u v hu hv he
    apply hn
    exact mem_arrowIdeal_pow.mpr (pathSpan_le_pathSpan (by omega)
      (mul_mem_pathSpan (mul_mem_pathSpan hu (mem_pathSpan_zero x)) hv))

private theorem length_lt_of_pow_le_ker {n : ℕ}
    (hn : arrowIdeal k (ReturnQuiver I) ^ n ≤ K) (m : SurvivingPath I) :
    m.val.2.2.length < n := by
  by_contra! hle
  have he : Φ (ι (ofPath m.val)) = 0 := by
    apply RingHom.mem_ker.mp (hn ?_)
    rw [mapAlgHom_ofPath, mem_arrowIdeal_pow]
    exact ofPath_mem_pathSpan (by simpa using hle)
  rw [h.returnQuiverHom_mapAlgHom] at he
  exact m.property (Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using congrArg fst he))

-- The cycle obtained by closing a maximal path evaluates to one under the dual trace.
private theorem back_mul_map_ofPath_notMem_ker (m : SurvivingPath I) (hm : m.IsMaximal) :
    ofArrow (Arrow.back m hm) * ι (ofPath m.val) ∉ K := by
  intro hx
  have he : Φ (ofArrow (Arrow.back m hm) * ι (ofPath m.val)) = 0 :=
    RingHom.mem_ker.mp hx
  rw [map_mul, ofArrow_eq_ofPath, h.returnQuiverHom_ofPath_toPath_back,
    h.returnQuiverHom_mapAlgHom] at he
  have hone := congrArg (dualTrace k _) he
  simp only [dualTrace_inr_mul, fst_inl, Basis.coord_apply, h.quotientBasis_repr_ideal_mk,
    ofPath_eq_single, pathAlgebraBasis_repr_single, Finsupp.single_eq_same, map_zero] at hone
  apply m.property
  rw [← one_smul k (ofPath m.val), hone, zero_smul]
  exact I.zero_mem

/-- All enlarged paths of length `n + 1` vanish in the trivial extension precisely
when all original paths of length `n` belong to the monomial ideal. -/
@[simp]
theorem arrowIdeal_pow_le_ker_returnQuiverHom_iff (n : ℕ) :
    arrowIdeal k (ReturnQuiver I) ^ (n + 1) ≤ K ↔ arrowIdeal k Q ^ n ≤ I := by
  constructor
  · intro hn x hx
    apply h.mem_iff.mpr
    intro q hq
    by_contra hsurv
    let m : SurvivingPath I := ⟨q, hsurv⟩
    have hlen : n ≤ m.val.2.2.length := mem_pathSpan_iff.mp (mem_arrowIdeal_pow.mp hx) q hq
    have hm : m.IsMaximal := m.isMaximal_def.mpr fun r _ =>
      (Nat.le_of_lt_succ (h.length_lt_of_pow_le_ker hn r)).trans hlen
    apply h.back_mul_map_ofPath_notMem_ker m hm
    apply hn
    rw [mem_arrowIdeal_pow, Nat.add_comm, mapAlgHom_ofPath, ofArrow_eq_ofPath]
    exact mul_mem_pathSpan (ofPath_mem_pathSpan (by simp))
      (ofPath_mem_pathSpan (by simpa using hlen))
  · intro hn
    rw [← Submodule.restrictScalars_le k, restrictScalars_arrowIdeal_pow,
      pathSpan_eq_span_image_basis, Submodule.span_le, coe_pathAlgebraBasis]
    rintro _ ⟨⟨i, j, p⟩, hp, rfl⟩
    exact RingHom.mem_ker.mpr (h.returnQuiverHom_ofPath_eq_zero hn p hp)

/-! ## Detecting individual return arrows -/

private theorem snd_ofPath_apply_maximal {i j : ReturnQuiver I} (p : Path i j)
    (hp : 2 ≤ p.length) (m : SurvivingPath I) (hm : m.IsMaximal) :
    (Φ (ofPath ⟨i, j, p⟩)).snd (h.quotientBasis m) = 0 := by
  rw [h.quotientBasis_apply, Ideal.Quotient.mk_eq_mk]
  apply h.snd_eq_zero_of_mul_mem
  intro a b u v hu hv he
  apply h.mem_iff.mpr
  intro q hq
  by_contra hn
  have hspan : u * ofPath m.val * v ∈ TwoSidedIdeal.span (ofPath '' {m.val}) :=
    TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _
      (TwoSidedIdeal.subset_span ⟨m.val, rfl, rfl⟩))
  have hle : q.2.2.length ≤ m.val.2.2.length := m.isMaximal_def.mp hm ⟨q, hn⟩
    (mem_span_ofPath_iff.mp hspan (Finsupp.mem_support_iff.mpr hq))
  have hge := mem_pathSpan_iff.mp
    (mul_mem_pathSpan (mul_mem_pathSpan hu (ofPath_mem_pathSpan le_rfl)) hv) q hq
  omega

private theorem snd_ofPath_apply_eq_repr (m : SurvivingPath I) (hm : m.IsMaximal)
    (q : Quiver.TotalPath (ReturnQuiver I)) :
    (Φ (ofPath q)).snd (h.quotientBasis m) =
      (pathAlgebraBasis k (ReturnQuiver I)).repr (ofPath q)
        ⟨_, _, Hom.toPath (Arrow.back m hm)⟩ := by
  let r : Quiver.TotalPath (ReturnQuiver I) := ⟨_, _, Hom.toPath (Arrow.back m hm)⟩
  by_cases hq : r = q
  · subst q
    simp only [r, h.returnQuiverHom_ofPath_toPath_back, snd_inr, Basis.coord_apply,
      Basis.repr_self, Finsupp.single_eq_same]
    rw [ofPath_eq_single, pathAlgebraBasis_repr_single, Finsupp.single_eq_same]
  conv_rhs => rw [ofPath_eq_single, pathAlgebraBasis_repr_single, Finsupp.single_eq_of_ne hq]
  obtain ⟨i, j, p⟩ := q
  by_cases hp : 2 ≤ p.length
  · exact h.snd_ofPath_apply_maximal p hp m hm
  cases p with
  | nil => simp only [← vertexIdempotent_eq_ofPath, h.returnQuiverHom_vertexIdempotent,
      snd_inl, LinearMap.zero_apply]
  | cons p a =>
    cases p with
    | cons => simp at hp
    | nil =>
      rw [← Hom.toPath]
      cases a with
      | old f => simp
      | back n hn =>
        rw [h.returnQuiverHom_ofPath_toPath_back, snd_inr, Basis.coord_apply,
          Basis.repr_self, Finsupp.single_eq_of_ne]
        rintro rfl
        exact hq rfl

/-- Evaluating the dual component on a maximal surviving path reads the coefficient
of its return arrow, even if there are infinitely many such arrows. -/
@[simp↓]
theorem snd_returnQuiverHom_apply_maximal (x : P) (m : SurvivingPath I) (hm : m.IsMaximal) :
    (Φ x).snd (h.quotientBasis m) =
      (pathAlgebraBasis k (ReturnQuiver I)).repr x ⟨_, _, Hom.toPath (Arrow.back m hm)⟩ := by
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, snd_add, LinearMap.add_apply, add_apply, hx, hy]
  | single q c =>
    simp only [single_eq_smul_ofPath, map_smul, snd_smul, LinearMap.smul_apply, smul_apply,
      h.snd_ofPath_apply_eq_repr m hm]

/-! ## The square bound and admissibility -/

-- Modulo the cut ideal every element comes from the original path algebra. For a
-- relation its representative must belong to the original ideal.
private theorem exists_sub_mem_cutIdeal_of_mem_ker {x : P} (hx : x ∈ K) :
    ∃ y ∈ I, x - ι y ∈ cutIdeal I := by
  let q := Ideal.Quotient.mkₐ k (cutIdeal I).asIdeal
  have hr : q.range ≤ (q.comp ι).range := by
    rw [← Algebra.adjoin_image_eq_range q adjoin_vertexIdempotents_union_arrows]
    apply Algebra.adjoin_le
    rintro _ ⟨_, (⟨⟨i⟩, rfl⟩ | ⟨⟨i, j, a⟩, rfl⟩), rfl⟩
    · refine (AlgHom.mem_range _).mpr ⟨vertexIdempotent k i, ?_⟩
      rw [AlgHom.comp_apply, mapAlgHom_vertexIdempotent, of_obj]
    · cases a with
      | old b =>
        refine (AlgHom.mem_range _).mpr ⟨ofArrow b, ?_⟩
        rw [AlgHom.comp_apply, mapAlgHom_ofArrow, of_map]
      | back m hm =>
        have he : q (ofArrow (Arrow.back m hm)) = 0 := by
          rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
          exact ofArrow_back_mem_cutIdeal I m hm
        rw [he]
        exact (q.comp ι).range.zero_mem
  obtain ⟨y, hy⟩ := (AlgHom.mem_range (q.comp ι)).mp (hr (q.mem_range_self x))
  simp only [q, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at hy
  have hc : x - ι y ∈ cutIdeal I := TwoSidedIdeal.mem_asIdeal.mp (Ideal.Quotient.eq.mp hy.symm)
  refine ⟨y, ?_, hc⟩
  have hker := TwoSidedIdeal.mem_sup_right (I := TwoSidedIdeal.ker Φ) hc
  rw [← h.ker_fstHom_comp_returnQuiverHom, TwoSidedIdeal.mem_ker, AlgHom.comp_apply,
    map_sub, h.returnQuiverHom_mapAlgHom] at hker
  have he : Φ x = 0 := RingHom.mem_ker.mp hx
  simpa only [he, fstHom_apply, zero_sub, fst_neg, fst_inl, neg_eq_zero,
    Ideal.Quotient.eq_zero_iff_mem] using hker

private theorem mem_arrowIdeal_sq_of_mem_cutIdeal {x : P}
    (hx : x ∈ cutIdeal I) (hz : (Φ x).snd = 0) : x ∈ arrowIdeal k (ReturnQuiver I) ^ 2 := by
  apply mem_arrowIdeal_pow.mpr
  apply mem_pathSpan_iff.mpr
  rintro ⟨i, j, p⟩ hp
  by_contra! hlen
  have hf := (mem_cutIdeal_iff I).mp hx (Finsupp.mem_support_iff.mpr hp)
  obtain ⟨_, ⟨⟨m, hm⟩, rfl⟩, l, r, he⟩ := Quiver.TotalPath.mem_pathsContaining_iff.mp hf
  have hi : Path.IsInfix (Hom.toPath (Arrow.back m hm)) p :=
    Path.isInfix_def.mpr ⟨l, r, he⟩
  dsimp only at hlen
  have heq := hi.eq_totalPath_of_length_eq
    (hi.length_le.antisymm (by rw [Path.length_toPath]; omega))
  apply hp
  rw [← heq, ← h.snd_returnQuiverHom_apply_maximal, hz, LinearMap.zero_apply]

/-- Every relation in the enlarged quiver is supported in lengths at least two
if and only if this holds for the original relations. -/
@[simp]
theorem ker_returnQuiverHom_le_arrowIdeal_sq_iff :
    K ≤ arrowIdeal k (ReturnQuiver I) ^ 2 ↔ I ≤ arrowIdeal k Q ^ 2 := by
  constructor
  · intro hK x hx
    apply mem_arrowIdeal_pow.mpr
    apply mem_pathSpan_iff.mpr
    intro p hp
    have : Nontrivial k := ⟨_, _, hp⟩
    have hm : ι (ofPath p) ∈ K := by
      apply RingHom.mem_ker.mpr
      simp only [AlgHom.coe_toRingHom, h.returnQuiverHom_mapAlgHom,
        Ideal.Quotient.eq_zero_iff_mem.mpr (h.mem_iff.mp hx p hp), inl_zero]
    simpa only [mapAlgHom_ofPath, ofPath_mem_arrowIdeal_pow_iff, Prefunctor.length_mapTotalPath]
      using hK hm
  · intro hI x hx
    obtain ⟨y, hy, hc⟩ := h.exists_sub_mem_cutIdeal_of_mem_ker hx
    have he : Φ x = 0 := RingHom.mem_ker.mp hx
    have hz : (Φ (x - ι y)).snd = 0 := by
      simp [he]
    have hmap := (ι).arrowIdeal_pow_le_comap (arrowIdeal k (ReturnQuiver I))
      (fun i j a => by rw [mapAlgHom_ofArrow]; exact ofArrow_mem_arrowIdeal _) 2
    exact (sub_add_cancel x (ι y)) ▸ Ideal.add_mem _
      (h.mem_arrowIdeal_sq_of_mem_cutIdeal hc hz) (Ideal.mem_comap.mp (hmap (hI hy)))

/-- The kernel of the return-quiver map is admissible exactly when the original
monomial ideal is admissible. Neither implication requires module finiteness. -/
@[simp]
theorem isAdmissibleIdeal_ker_returnQuiverHom_iff :
    IsAdmissibleIdeal K ↔ IsAdmissibleIdeal I := by
  constructor
  · intro hK
    obtain ⟨n, hn⟩ := hK.exists_arrowIdeal_pow_le
    exact ⟨⟨n, (h.arrowIdeal_pow_le_ker_returnQuiverHom_iff n).mp
      ((Ideal.pow_le_pow_right (Nat.le_succ n)).trans hn)⟩,
      h.ker_returnQuiverHom_le_arrowIdeal_sq_iff.mp hK.le_arrowIdeal_sq⟩
  · intro hI
    obtain ⟨n, hn⟩ := hI.exists_arrowIdeal_pow_le
    exact ⟨⟨n + 1, (h.arrowIdeal_pow_le_ker_returnQuiverHom_iff n).mpr hn⟩,
      h.ker_returnQuiverHom_le_arrowIdeal_sq_iff.mpr hI.le_arrowIdeal_sq⟩

end TauCeti.PathAlgebra.IsMonomialIdeal
