/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovSeries.Map
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.Group.Torsion

/-!
# Homogeneous Novikov series

Let `f : H → ι` be a degree function on the exponents of Novikov series. A Novikov series is
*homogeneous of degree `i`* when its support lies in the fibre `f ⁻¹' {i}`. These series form the
submodule `TauCeti.NovikovSeries.gradeBy R N f i`, the Novikov analogue of Mathlib's
`AddMonoidAlgebra.gradeBy`. For an additive degree function the pieces multiply as a graded
monoid, and they are independent.

Unlike the group ring, the Novikov ring is in general *not* the direct sum of its homogeneous
pieces: a series whose support meets infinitely many fibres is not a finite sum of homogeneous
series. The homogeneous pieces span exactly the series whose support meets finitely many fibres,
so the Novikov series are their internal direct sum exactly when every support does. Over a
nontrivial ring and for an additive degree `δ`, this happens exactly when the period vanishes or
`δ` takes finitely many values. For a degree with values in a torsion-free cancellative monoid,
such as twice the first Chern class on the second homology of a symplectic manifold with its area
period, it happens exactly when the period or the degree vanishes. The homogeneous pieces span
exactly the finitely supported series as soon as the period `N` is bounded above on every fibre of
`f`, for instance when `f` is injective. In that case the
graded ring spanned by homogeneous series is the group ring `R[H]`, and the Novikov ring is its
period completion. This is the situation of the coefficient ring of capped Hamiltonian Floer
theory on a spherically monotone symplectic manifold, graded by twice the first Chern number.

## Main definitions

* `TauCeti.NovikovSeries.supported R N s`: the Novikov series supported in the set `s`.
* `TauCeti.NovikovSeries.supportedSubalgebra S R N s`: the subalgebra of series supported in an
  additive submonoid or subgroup `s`.
* `TauCeti.NovikovSeries.gradeBy R N f i`: the Novikov series of degree `i` for the degree
  function `f`.
* `TauCeti.NovikovSeries.gradeProj R N f i`: the homogeneous component of degree `i` of a
  series.
* `TauCeti.NovikovSeries.gradeByCoeff N 𝒱 δ D`: for coefficients in a module `V` graded by `𝒱`
  and a degree `δ` on the exponents, the series of degree `D`, those whose coefficient at `A` has
  degree `D - δ A`. For `R` itself concentrated in degree `0` these are the pieces `gradeBy`
  (`TauCeti.NovikovSeries.gradeByCoeff_ite_eq_gradeBy`).
* `TauCeti.NovikovSeries.gradeProjCoeff N 𝒱 δ k` projects each coefficient at `h` onto
  degree `k - δ h` in the decomposition `𝒱`.

## Main results

* `TauCeti.NovikovSeries.iSupIndep_gradeByCoeff` transfers independence to total degrees.
* `TauCeti.NovikovSeries.mem_iSup_gradeByCoeff_iff_finite_gradeProjCoeff` characterizes finite
  sums of homogeneous series by finiteness of the set of nonzero total projections.
* `TauCeti.NovikovSeries.gradeBy.gradedMonoid`: for an additive degree function, the homogeneous
  pieces form a graded monoid.
* `TauCeti.NovikovSeries.iSupIndep_gradeBy`: the homogeneous pieces are independent.
* `TauCeti.NovikovSeries.ofAddMonoidAlgebra_mem_gradeBy_iff`: the inclusion of the group ring
  preserves and reflects the degree.
* `TauCeti.NovikovSeries.map_mem_gradeBy`: the pushforward `TauCeti.NovikovSeries.map` along an
  exponent homomorphism compatible with the degrees preserves the degree, and it also reflects it
  along injective maps (`TauCeti.NovikovSeries.map_mem_gradeBy_iff`).
* `TauCeti.NovikovSeries.inverse_mem_gradeBy`: for an additive degree function, the inverse of a
  homogeneous unit is homogeneous, of the opposite degree.
* `TauCeti.NovikovSeries.finite_support_of_mem_gradeBy`: a homogeneous series is finitely
  supported when the period is bounded above on its fibre.
* `TauCeti.NovikovSeries.mem_iSup_gradeBy_iff`: if the period is bounded above on every fibre,
  the homogeneous pieces span exactly the finitely supported series.
* `TauCeti.NovikovSeries.eq_single_of_mem_gradeBy`: for an injective degree function, every
  homogeneous series is a monomial.
* `TauCeti.NovikovSeries.mem_iSup_gradeBy_iff_finite`: a series is a finite sum of homogeneous
  series exactly when its support meets finitely many degrees.
* `TauCeti.NovikovSeries.isInternal_gradeBy_iff`: the Novikov ring is the internal direct sum of
  its homogeneous pieces exactly when every series meets finitely many degrees.
* `TauCeti.NovikovSeries.isInternal_gradeBy_iff_eq_zero_or_finite_range`: for an additive degree
  `δ` over a nontrivial ring, this happens exactly when the period vanishes or `δ` has finite range.
* `TauCeti.NovikovSeries.isInternal_gradeBy_iff_eq_zero_or_eq_zero`: for an additive degree with
  values in a torsion-free cancellative monoid and nontrivial coefficients, this happens exactly
  when the period or the degree vanishes, since a nonzero degree `δ` takes the infinitely many
  values `n δ(C)` for a class `C` with `δ(C) ≠ 0`.
* `TauCeti.NovikovSeries.single_mem_gradeByCoeff_iff_of_mem`: for pairwise disjoint pieces of
  the coefficient module, a nonzero homogeneous monomial has exactly one degree.
* `TauCeti.NovikovSeries.map_mem_gradeByCoeff`: a pushforward of Novikov series whose coefficient
  map and exponent map respect the degrees preserves the degree.
* `TauCeti.NovikovSeries.image_support_subset_of_mem_gradeByCoeff`: homogeneous generators of
  the coefficient pieces bound the possible exponent degrees of a homogeneous series.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, the construction of
  the Novikov ring in the chapter on quantum cohomology.
-/

public section

noncomputable section

open Function Set
open scoped DirectSum

namespace TauCeti

namespace NovikovSeries

variable {S R H ι : Type*}

section Semiring

variable [Semiring R]

section AddZeroClass

variable [AddZeroClass H] {N : H →+ ℝ}

variable (R N) in
/-- The Novikov series supported in the set `s`, the Novikov analogue of `Finsupp.supported`. -/
def supported (s : Set H) : Submodule R (NovikovSeries R H N) where
  carrier := {a | a.support ⊆ s}
  zero_mem' := by simp
  add_mem' ha hb := (support_add_subset _ _).trans (union_subset ha hb)
  smul_mem' r _ ha := (support_smul_subset r _).trans ha

/-- A series lies in `supported R N s` exactly when its support lies in `s`. -/
theorem mem_supported {s : Set H} {a : NovikovSeries R H N} :
    a ∈ supported R N s ↔ a.support ⊆ s :=
  Iff.rfl

end AddZeroClass

section AddMonoid

variable [CommSemiring S] [Algebra S R] [AddMonoid H] {N : H →+ ℝ}
    {M : Type*} [SetLike M H] [AddSubmonoidClass M H]

variable (S R N) in
/-- The subalgebra of Novikov series supported in the additive submonoid or subgroup `s`. -/
def supportedSubalgebra (s : M) : Subalgebra S (NovikovSeries R H N) where
  carrier := {a | a.support ⊆ s}
  add_mem' ha hb := (support_add_subset _ _).trans (Set.union_subset ha hb)
  mul_mem' ha hb h hh := by
    obtain ⟨a, ha', b, hb', rfl⟩ := support_mul_subset _ _ hh
    exact add_mem (ha ha') (hb hb')
  algebraMap_mem' r h hh := by
    rw [algebraMap_apply] at hh
    exact (Set.mem_singleton_iff.1 (support_single_subset 0 (algebraMap S R r) hh)) ▸
      zero_mem s

variable (S R N) in
/-- The carrier of `supportedSubalgebra S R N s` consists of series supported in `s`. -/
@[simp]
theorem coe_supportedSubalgebra (s : M) :
    (supportedSubalgebra S R N s : Set (NovikovSeries R H N)) = {a | a.support ⊆ (s : Set H)} := by
  rfl

variable (S R N) in
/-- A series lies in `supportedSubalgebra S R N s` exactly when its support lies in `s`. -/
@[simp]
theorem mem_supportedSubalgebra {s : M} {a : NovikovSeries R H N} :
    a ∈ supportedSubalgebra S R N s ↔ a.support ⊆ s :=
  Iff.rfl

end AddMonoid

section AddZeroClass

variable [AddZeroClass H] {N : H →+ ℝ}

variable (R N) in
/-- The Novikov series of degree `i` for the degree function `f`: those whose support lies in
the fibre `f ⁻¹' {i}`. -/
def gradeBy (f : H → ι) (i : ι) : Submodule R (NovikovSeries R H N) :=
  supported R N (f ⁻¹' {i})

/-- A series has degree `i` exactly when its support lies in the fibre over `i`. -/
theorem mem_gradeBy_iff {f : H → ι} {i : ι} {a : NovikovSeries R H N} :
    a ∈ gradeBy R N f i ↔ a.support ⊆ f ⁻¹' {i} :=
  Iff.rfl

/-- The monomial `r e^h` has degree `f h`. -/
theorem single_mem_gradeBy (f : H → ι) (h : H) (r : R) :
    (single h r : NovikovSeries R H N) ∈ gradeBy R N f (f h) := fun _ hg => by
  rw [mem_singleton_iff.1 (support_single_subset h r hg), mem_preimage, mem_singleton_iff]

/-- A nonzero monomial `r e^h` has degree `i` exactly when `f h = i`. -/
theorem single_mem_gradeBy_iff {f : H → ι} {h : H} {r : R} (hr : r ≠ 0) {i : ι} :
    (single h r : NovikovSeries R H N) ∈ gradeBy R N f i ↔ f h = i :=
  ⟨fun hs => hs (mem_support.2 (by rwa [coeff_single_same])),
    fun hi => hi ▸ single_mem_gradeBy f h r⟩

/-- Composing the degree function with an injective map of degrees does not change the pieces;
for instance, negating both the degree function and the degree. -/
theorem gradeBy_comp_of_injective {κ : Type*} {g : ι → κ} (hg : Injective g) (f : H → ι)
    (i : ι) : gradeBy R N (g ∘ f) (g i) = gradeBy R N f i := by
  rw [gradeBy, gradeBy, preimage_comp, ← image_singleton, hg.preimage_image]

/-- There are no nonzero series of a degree that no exponent has. -/
theorem gradeBy_eq_bot {f : H → ι} {i : ι} (hi : i ∉ range f) : gradeBy R N f i = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun a ha => support_eq_empty.1 ?_
  exact eq_empty_of_forall_notMem fun h hh => hi ⟨h, ha hh⟩

/-- If every exponent has degree `i`, every series is homogeneous of degree `i`. -/
theorem gradeBy_eq_top {f : H → ι} {i : ι} (hf : ∀ h, f h = i) : gradeBy R N f i = ⊤ :=
  Submodule.eq_top_iff'.2 fun _ h _ => hf h

/-- Homogeneous series of different degrees span independent submodules. -/
theorem iSupIndep_gradeBy (f : H → ι) : iSupIndep (gradeBy R N f) := by
  intro i
  -- Every homogeneous piece of degree `j ≠ i` consists of series avoiding the fibre over `i`.
  have hle : ⨆ (j) (_ : j ≠ i), gradeBy R N f j ≤ supported R N (f ⁻¹' {i})ᶜ :=
    iSup₂_le fun j hj a ha h hh => by
      rw [mem_compl_iff, mem_preimage, mem_singleton_iff, (ha hh : f h = j)]
      exact hj
  refine (Submodule.disjoint_def.2 fun a ha ha' => support_eq_empty.1 ?_).mono_right hle
  exact eq_empty_of_forall_notMem fun h hh => ha' hh (ha hh)

/-- A homogeneous series is finitely supported if the period is bounded above on its fibre. -/
theorem finite_support_of_mem_gradeBy {f : H → ι} {i : ι} (hf : BddAbove (N '' (f ⁻¹' {i})))
    {a : NovikovSeries R H N} (ha : a ∈ gradeBy R N f i) : a.support.Finite :=
  finite_support_iff_bddAbove_image.2 (hf.mono (image_mono ha))

/-- A finitely supported series is a finite sum of homogeneous series. -/
theorem ofFinsupp_mem_iSup_gradeBy (f : H → ι) (x : H →₀ R) :
    ofFinsupp x ∈ ⨆ i, gradeBy R N f i := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add h r x _ _ hx =>
    rw [map_add, ofFinsupp_single]
    exact add_mem (Submodule.mem_iSup_of_mem (f h) (single_mem_gradeBy f h r)) hx

/-- If the period is bounded above on every fibre of the degree function, the homogeneous series
span exactly the finitely supported series. -/
theorem mem_iSup_gradeBy_iff {f : H → ι} (hf : ∀ i, BddAbove (N '' (f ⁻¹' {i})))
    {a : NovikovSeries R H N} : a ∈ ⨆ i, gradeBy R N f i ↔ a.support.Finite := by
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · exact Submodule.iSup_induction (motive := fun b => b.support.Finite) _ ha
      (fun i _ hb => finite_support_of_mem_gradeBy (hf i) hb) (by simp)
      fun _ _ hb hc => (hb.union hc).subset (support_add_subset _ _)
  · obtain ⟨x, rfl⟩ := mem_range_ofFinsupp_iff.2 ha
    exact ofFinsupp_mem_iSup_gradeBy f x

/-- For an injective degree function, a series of the degree of `h` is the monomial at `h`
with its own coefficient. -/
theorem eq_single_of_mem_gradeBy {f : H → ι} (hf : Injective f) {h : H}
    {a : NovikovSeries R H N} (ha : a ∈ gradeBy R N f (f h)) : a = single h (a.coeff h) := by
  ext g
  by_cases hg : g = h
  · rw [hg, coeff_single_same]
  · rw [coeff_single_of_ne hg]
    by_contra hag
    exact hg (hf (ha (mem_support.2 hag)))

section Proj

variable [DecidableEq ι]

variable (R N) in
/-- The homogeneous component of degree `i` of a Novikov series for the degree function `f`: the
coefficients at exponents of degree `i`, with all other coefficients set to zero. -/
def gradeProj (f : H → ι) (i : ι) : NovikovSeries R H N →ₗ[R] NovikovSeries R H N where
  toFun a := ⟨fun h => if f h = i then a.coeff h else 0, fun C => (a.finite_lt C).subset
    fun h hh => ⟨fun ha => hh.1 (by simp [ha]), hh.2⟩⟩
  map_add' a b := by
    ext h
    by_cases hh : f h = i <;> simp [hh, coeff_add]
  map_smul' r a := by
    ext h
    by_cases hh : f h = i <;> simp [hh, coeff_smul]

/-- The coefficients of the homogeneous component of degree `i`. -/
@[simp]
theorem coeff_gradeProj (f : H → ι) (i : ι) (a : NovikovSeries R H N) (h : H) :
    (gradeProj R N f i a).coeff h = if f h = i then a.coeff h else 0 :=
  (rfl)

/-- The homogeneous component of degree `i` is homogeneous of degree `i`. -/
theorem gradeProj_mem_gradeBy (f : H → ι) (i : ι) (a : NovikovSeries R H N) :
    gradeProj R N f i a ∈ gradeBy R N f i := mem_gradeBy_iff.2 fun h hh => by
  rw [mem_support, coeff_gradeProj] at hh
  by_contra hne
  exact hh (ite_eq_right hne)

/-- A series of degree `i` is its own homogeneous component of degree `i`. -/
theorem gradeProj_eq_self_of_mem_gradeBy {f : H → ι} {i : ι} {a : NovikovSeries R H N}
    (ha : a ∈ gradeBy R N f i) : gradeProj R N f i a = a := by
  ext h
  rw [coeff_gradeProj]
  split_ifs with hh
  · rfl
  · by_contra hne
    exact hh (mem_gradeBy_iff.1 ha (mem_support.2 (Ne.symm hne)))

/-- A series of degree `j` has no homogeneous component of a different degree `i`. -/
theorem gradeProj_eq_zero_of_mem_gradeBy {f : H → ι} {i j : ι} (hij : j ≠ i)
    {a : NovikovSeries R H N} (ha : a ∈ gradeBy R N f j) : gradeProj R N f i a = 0 := by
  ext h
  rw [coeff_gradeProj, coeff_zero]
  split_ifs with hh
  · by_contra hne
    exact hij ((mem_gradeBy_iff.1 ha (mem_support.2 hne) : f h = j).symm.trans hh)
  · rfl

/-- The sum of the homogeneous components of the degrees in a finite set `s` keeps the
coefficients at the exponents whose degree lies in `s`. -/
theorem coeff_sum_gradeProj (f : H → ι) (s : Finset ι) (a : NovikovSeries R H N) (h : H) :
    (∑ i ∈ s, gradeProj R N f i a).coeff h = if f h ∈ s then a.coeff h else 0 := by
  simp [coeff_sum, Finset.sum_ite_eq]

/-- If the degrees of the support of `a` lie in the finite set `s`, then `a` is the sum of its
homogeneous components of the degrees in `s`. -/
theorem sum_gradeProj_eq_self {f : H → ι} {s : Finset ι} {a : NovikovSeries R H N}
    (hs : f '' a.support ⊆ s) : ∑ i ∈ s, gradeProj R N f i a = a := by
  ext h
  rw [coeff_sum_gradeProj]
  split_ifs with hh
  · rfl
  · by_contra hne
    exact hh (hs ⟨h, mem_support.2 (Ne.symm hne), rfl⟩)

/-- The homogeneous component of degree `i` of a sum of homogeneous series, one of each degree, is
the summand of degree `i`. -/
theorem gradeProj_coeAddMonoidHom (f : H → ι) (x : ⨁ i, gradeBy R N f i) (i : ι) :
    gradeProj R N f i (DirectSum.coeAddMonoidHom (gradeBy R N f) x) = x i := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of j y =>
    rw [DirectSum.coeAddMonoidHom_of]
    by_cases hji : j = i
    · subst hji
      rw [DirectSum.of_eq_same, gradeProj_eq_self_of_mem_gradeBy y.property]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hji),
        gradeProj_eq_zero_of_mem_gradeBy hji y.property, ZeroMemClass.coe_zero]
  | add x y hx hy => simp only [map_add, hx, hy, DirectSum.add_apply, AddMemClass.coe_add]

end Proj

/-- A series is a finite sum of homogeneous series exactly when its support meets only finitely
many degrees. -/
theorem mem_iSup_gradeBy_iff_finite {f : H → ι} {a : NovikovSeries R H N} :
    a ∈ ⨆ i, gradeBy R N f i ↔ (f '' a.support).Finite := by
  classical
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · exact Submodule.iSup_induction (motive := fun b => (f '' b.support).Finite) _ ha
      (fun i b hb => (finite_singleton i).subset (image_subset_iff.2 (mem_gradeBy_iff.1 hb)))
      (by simp)
      fun b c hb hc => (hb.union hc).subset
        ((image_mono (support_add_subset b c)).trans (image_union f _ _).subset)
  · rw [← sum_gradeProj_eq_self (f := f) (s := ha.toFinset) (a := a) (by simp)]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i (gradeProj_mem_gradeBy f i a)

/-- The homogeneous series span all Novikov series exactly when every series meets only finitely
many degrees. -/
theorem iSup_gradeBy_eq_top_iff {f : H → ι} :
    ⨆ i, gradeBy R N f i = ⊤ ↔ ∀ a : NovikovSeries R H N, (f '' a.support).Finite := by
  simp only [Submodule.eq_top_iff', mem_iSup_gradeBy_iff_finite]

/-- The Novikov series form the internal direct sum of their homogeneous pieces exactly when
every series meets only finitely many degrees. -/
theorem isInternal_gradeBy_iff [DecidableEq ι] {f : H → ι} :
    DirectSum.IsInternal (gradeBy R N f) ↔ ∀ a : NovikovSeries R H N, (f '' a.support).Finite := by
  refine ⟨fun h => iSup_gradeBy_eq_top_iff.1 h.submodule_iSup_eq_top,
    fun h => ⟨fun x y hxy => DirectSum.ext fun i => Subtype.ext ?_, fun a => ?_⟩⟩
  · -- The summands are recovered as homogeneous components.
    rw [← gradeProj_coeAddMonoidHom, ← gradeProj_coeAddMonoidHom, hxy]
  · -- `a` is the sum of its finitely many homogeneous components.
    refine ⟨∑ i ∈ (h a).toFinset, DirectSum.of (fun i => gradeBy R N f i) i
      ⟨gradeProj R N f i a, gradeProj_mem_gradeBy f i a⟩, ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    exact sum_gradeProj_eq_self (by simp)

end AddZeroClass

/-- For an additive degree function, the homogeneous Novikov series form a graded monoid. -/
instance gradeBy.gradedMonoid [AddMonoid H] {N : H →+ ℝ} [AddMonoid ι] (f : H →+ ι) :
    SetLike.GradedMonoid (gradeBy R N f) where
  one_mem h hh := by
    rw [← single_zero_one] at hh
    rw [mem_preimage, mem_singleton_iff, mem_singleton_iff.1 (support_single_subset 0 1 hh),
      map_zero]
  mul_mem i j a b ha hb h hh := by
    obtain ⟨u, hu, v, hv, rfl⟩ := support_mul_subset a b hh
    rw [mem_preimage, mem_singleton_iff, map_add, (ha hu : f u = i), (hb hv : f v = j)]

section Internal

variable [AddGroup H] {N : H →+ ℝ}

/-- For the degree function `2 • c` of an integer-valued homomorphism `c`, the monomial `r e^(k h)`
has degree `2 k c(h)`. -/
theorem single_zsmul_mem_gradeBy_two_smul (c : H →+ ℤ) (k : ℤ) (h : H) (r : R) :
    (single (k • h) r : NovikovSeries R H N) ∈ gradeBy R N (2 • c : H →+ ℤ) (2 * k * c h) := by
  convert single_mem_gradeBy (R := R) (N := N) (2 • c : H →+ ℤ) (k • h) r using 2
  simp only [map_zsmul, AddMonoidHom.smul_apply, smul_eq_mul]
  ring

/-- With nontrivial coefficients, if the period is nonzero and the additive degree `δ` takes
infinitely many values, some Novikov series meets infinitely many degrees. -/
theorem exists_infinite_image_support {R : Type*} [Zero R] [Nontrivial R]
    [AddMonoid ι] (hN : N ≠ 0) {δ : H →+ ι}
    (hδ : (range δ).Infinite) : ∃ a : NovikovSeries R H N, (δ '' a.support).Infinite := by
  -- Choose exponents `u n` whose degrees are pairwise distinct and whose periods grow by at least
  -- one at each step.
  obtain ⟨u, hu⟩ := seq_of_forall_finite_exists
    (P := fun c t => δ c ∉ δ '' t ∧ ∀ x ∈ t, N x + 1 ≤ N c) fun t ht => by
      obtain ⟨K, hK⟩ := (ht.image fun x => N x + 1).bddAbove
      obtain ⟨_, ⟨c, hc, rfl⟩, hct⟩ :=
        ((AddMonoidHom.infinite_image_setOf_le hN hδ K).sdiff (ht.image δ)).nonempty
      exact ⟨c, hct, fun x hx => (hK (mem_image_of_mem _ hx)).trans hc⟩
  have hinj : Injective (δ ∘ u) := by
    intro m n hmn
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (hu n).1 ⟨u m, mem_image_of_mem u hlt, hmn⟩
    · exact (hu m).1 ⟨u n, mem_image_of_mem u hlt, hmn.symm⟩
  have hgrow : ∀ n : ℕ, N (u 0) + n ≤ N (u n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := (hu (n + 1)).2 (u n) (mem_image_of_mem u (Nat.lt_succ_self n))
      push_cast
      linarith
  obtain ⟨x, hx⟩ := exists_ne (0 : R)
  -- The series with coefficient `x` at every `u n` meets every degree `δ (u n)`.
  let a : NovikovSeries R H N :=
    { coeff := (range u).indicator (fun _ => x)
      finite_lt C := by
        refine ((Finset.range ⌈C - N (u 0)⌉₊).finite_toSet.image u).subset ?_
        rintro h ⟨hh, hhC⟩
        obtain ⟨n, rfl⟩ := mem_of_indicator_ne_zero hh
        refine ⟨n, Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_ceil.2 ?_)), rfl⟩
        linarith [hgrow n] }
  refine ⟨a, ?_⟩
  have hsupp : a.support = range u := by
    ext h
    simp [a, mem_support, hx]
  rw [hsupp, ← range_comp]
  exact infinite_range_of_injective hinj

/-- With nontrivial coefficients, every Novikov series meets only finitely many degrees of
an additive degree `δ` exactly when the period vanishes or `δ` takes only finitely many values. -/
theorem forall_finite_image_support_iff_eq_zero_or_finite_range {R : Type*} [Zero R] [Nontrivial R]
    [AddMonoid ι]
    (δ : H →+ ι) :
    (∀ a : NovikovSeries R H N, (δ '' a.support).Finite) ↔ N = 0 ∨ (range δ).Finite := by
  refine ⟨fun h => ?_, fun h a => ?_⟩
  · by_contra! hc
    obtain ⟨a, ha⟩ := exists_infinite_image_support (R := R) hc.1 hc.2
    exact ha (h a)
  · rcases h with hN | hδ
    · have hfin : a.support.Finite := finite_support_iff_bddAbove_image.mpr
        ⟨0, by rintro _ ⟨c, _, rfl⟩; simp [hN]⟩
      exact hfin.image _
    · exact hδ.subset (image_subset_range _ _)

/-- Over a nontrivial ring, the Novikov series are the internal direct sum of their homogeneous
pieces for an additive degree `δ` exactly when the period vanishes, so that every series is
finitely supported, or `δ` takes only finitely many values. -/
theorem isInternal_gradeBy_iff_eq_zero_or_finite_range [Nontrivial R] [AddMonoid ι]
    [DecidableEq ι] (δ : H →+ ι) :
    DirectSum.IsInternal (gradeBy R N δ) ↔ N = 0 ∨ (range δ).Finite := by
  rw [isInternal_gradeBy_iff, forall_finite_image_support_iff_eq_zero_or_finite_range]

end Internal

section Units

variable [AddMonoid H] {N : H →+ ℝ}

/-- For an additive degree function, the homogeneous component of degree `i + j` of `a * b`, with
`a` homogeneous of degree `i`, is `a` times the homogeneous component of degree `j` of `b`. -/
theorem gradeProj_add_mul_of_mem_gradeBy [AddLeftCancelMonoid ι] [DecidableEq ι] (f : H →+ ι)
    {i : ι} {a : NovikovSeries R H N} (ha : a ∈ gradeBy R N f i) (j : ι)
    (b : NovikovSeries R H N) :
    gradeProj R N f (i + j) (a * b) = a * gradeProj R N f j b := by
  ext h
  -- Both coefficients are sums over the pairs `(u, v)` of support exponents of `a` and `b`.
  rw [coeff_gradeProj, coeff_mul a b h,
    coeff_mul_eq_sum (b := gradeProj R N f j b) (s := (finite_setOf_add_eq a b h).toFinset)
      (fun p hp ↦ ((finite_setOf_add_eq a b h).mem_toFinset.1 hp).1) fun u v huv hu hv ↦
      (finite_setOf_add_eq a b h).mem_toFinset.2 ⟨huv, hu, fun hb ↦ hv (by simp [hb])⟩]
  -- In each pair `(u, v)` either `a.coeff u = 0`, or `u` has degree `i` and so `h = u + v` has
  -- degree `i + f v`.
  have key : ∀ p ∈ (finite_setOf_add_eq a b h).toFinset, a.coeff p.1 = 0 ∨ f h = i + f p.2 :=
    fun p hp ↦ (em _).imp_right fun hu ↦ by
      rw [← ((finite_setOf_add_eq a b h).mem_toFinset.1 hp).1, map_add,
        mem_gradeBy_iff.1 ha (mem_support.2 hu)]
  split_ifs with hh
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    rcases key p hp with hu | hu
    · simp [hu]
    · rw [coeff_gradeProj, ite_eq_left (add_left_cancel (hu.symm.trans hh))]
  · refine (Finset.sum_eq_zero fun p hp ↦ ?_).symm
    rcases key p hp with hu | hu
    · simp [hu]
    · rw [coeff_gradeProj, ite_eq_right fun hj ↦ hh (by rw [hu, hj]), mul_zero]

variable [AddGroup ι] (f : H →+ ι)

/-- **The inverse of a homogeneous series is homogeneous.** For an additive degree function, the
inverse of a homogeneous unit of degree `i` is homogeneous of degree `-i`; the inverse
`Ring.inverse` of a series that is not a unit is `0`, of every degree. -/
theorem inverse_mem_gradeBy {i : ι} {a : NovikovSeries R H N} (ha : a ∈ gradeBy R N f i) :
    Ring.inverse a ∈ gradeBy R N f (-i) := by
  classical
  by_cases hu : IsUnit a
  · -- The homogeneous component of degree `-i` of the inverse is again a right inverse of `a`.
    have h : a * gradeProj R N f (-i) (Ring.inverse a) = 1 := by
      rw [← gradeProj_add_mul_of_mem_gradeBy f ha, add_neg_cancel, Ring.mul_inverse_cancel a hu,
        gradeProj_eq_self_of_mem_gradeBy (SetLike.GradedOne.one_mem (A := gradeBy R N f))]
    rw [← mul_one (Ring.inverse a), ← h, ← mul_assoc, Ring.inverse_mul_cancel a hu, one_mul]
    exact gradeProj_mem_gradeBy _ _ _
  · rw [Ring.inverse_non_unit a hu]
    exact zero_mem _

end Units

section Additive

variable [Nontrivial R] [AddGroup H] {N : H →+ ℝ} [AddCancelMonoid ι] (δ : H →+ ι)

/-- For an additive degree with values in a torsion-free cancellative monoid, every Novikov series
meets only finitely many degrees exactly when the period or the degree vanishes. -/
theorem forall_finite_image_support_iff {R : Type*} [Zero R] [Nontrivial R]
    [IsAddTorsionFree ι] :
    (∀ a : NovikovSeries R H N, (δ '' a.support).Finite) ↔ N = 0 ∨ δ = 0 := by
  rw [forall_finite_image_support_iff_eq_zero_or_finite_range]
  refine or_congr_right ⟨fun hδ => AddMonoidHom.ext fun C => ?_, fun hδ => ?_⟩
  · -- A class `C` of nonzero degree has the infinitely many distinct multiples `n δ(C)` as degrees.
    by_contra hC
    rw [_root_.zero_apply] at hC
    refine (infinite_range_of_injective (IsAddTorsionFree.nsmul_left_injective hC)).mono ?_ hδ
    rintro _ ⟨n, rfl⟩
    exact ⟨n • C, map_nsmul δ n C⟩
  · subst hδ
    exact (finite_singleton 0).subset (by simp)

/-- **Criterion for an internally graded Novikov ring.** For an additive degree with values in a
torsion-free cancellative monoid and nontrivial coefficients, the Novikov series form the internal
direct sum of their homogeneous pieces exactly when the period or the degree vanishes. -/
theorem isInternal_gradeBy_iff_eq_zero_or_eq_zero [IsAddTorsionFree ι] [DecidableEq ι] :
    DirectSum.IsInternal (gradeBy R N δ) ↔ N = 0 ∨ δ = 0 := by
  rw [isInternal_gradeBy_iff, forall_finite_image_support_iff]

end Additive

end Semiring

section Ring

variable [Ring R] [AddMonoid H] {N : H →+ ℝ}

/-- Subtracting `1` from a series supported in an additive submonoid or subgroup `S` keeps it
supported in `S`. -/
theorem support_sub_one_subset {M : Type*} [SetLike M H] [AddSubmonoidClass M H] {S : M}
    {u : NovikovSeries R H N} (hsupp : u.support ⊆ S) : (u - 1).support ⊆ S :=
  (mem_supportedSubalgebra ℤ R N).1 (sub_mem ((mem_supportedSubalgebra ℤ R N).2 hsupp)
    (one_mem (supportedSubalgebra ℤ R N S)))

end Ring

section Map

variable {T H' : Type*} [Semiring R] [Semiring T] [AddZeroClass H] [AddZeroClass H']
  {N : H →+ ℝ} {N' : H' →+ ℝ} (ρ : R →+ T) (φ : H →+ H')
  (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h) {f : H → ι} {f' : H' → ι}

/-- **Pushforwards preserve degrees.** If the degree `f'` of `φ h` is the degree `f h` of `h`, the
pushforward along `φ` sends series of degree `i` to series of degree `i`. -/
theorem map_mem_gradeBy (hf : ∀ h, f' (φ h) = f h) {i : ι} {a : NovikovSeries R H N}
    (ha : a ∈ gradeBy R N f i) : map ρ φ hφ a ∈ gradeBy T N' f' i := by
  intro h' hh'
  obtain ⟨h, hh, rfl⟩ := support_map_subset ρ φ hφ a hh'
  rw [mem_preimage, hf]
  exact ha hh

/-- Along injective coefficient and exponent maps, the pushforward also reflects degrees. -/
theorem map_mem_gradeBy_iff (hρ : Injective ρ) (hinj : Injective φ) (hf : ∀ h, f' (φ h) = f h)
    {i : ι} {a : NovikovSeries R H N} :
    map ρ φ hφ a ∈ gradeBy T N' f' i ↔ a ∈ gradeBy R N f i := by
  refine ⟨fun ha h hh => ?_, map_mem_gradeBy ρ φ hφ hf⟩
  have hφh : φ h ∈ (map ρ φ hφ a).support := by
    rw [mem_support, coeff_map_of_injective ρ φ hφ hinj, ← map_zero ρ]
    exact hρ.ne (mem_support.1 hh)
  have := ha hφh
  rwa [mem_preimage, hf] at this

end Map

/-- The inclusion of the group ring into the Novikov series preserves and reflects the degree. -/
theorem ofAddMonoidAlgebra_mem_gradeBy_iff [CommSemiring R] [AddMonoid H] {N : H →+ ℝ}
    {f : H → ι} {i : ι} {x : AddMonoidAlgebra R H} :
    (ofAddMonoidAlgebra x : NovikovSeries R H N) ∈ gradeBy R N f i ↔
      x ∈ AddMonoidAlgebra.gradeBy R f i := by
  simp only [mem_gradeBy_iff, AddMonoidAlgebra.mem_gradeBy_iff, subset_def, mem_support,
    coeff_ofAddMonoidAlgebra, Finset.mem_coe, Finsupp.mem_support_iff]

section GradeByCoeff

variable {Γ : Type*} [AddGroup Γ] [AddZeroClass H] {N : H →+ ℝ} [Semiring R] {V : Type*}
  [AddCommMonoid V] [Module R V]

variable (N) in
/-- The Novikov series of degree `D` with coefficients in a graded module: for a grading `𝒱` of
`V` and a degree `δ A` of the exponents, those `v` with `v_A ∈ 𝒱 (D - δ A)` for every `A`. For
`V = R` concentrated in degree `0` these are the series supported on `δ⁻¹ {D}`
(`TauCeti.NovikovSeries.gradeByCoeff_ite_eq_gradeBy`). -/
def gradeByCoeff (𝒱 : Γ → Submodule R V) (δ : H → Γ) (D : Γ) :
    Submodule R (NovikovSeries V H N) where
  carrier := {v | ∀ A, v.coeff A ∈ 𝒱 (D - δ A)}
  zero_mem' A := by simp
  add_mem' hv hw A := by simpa using add_mem (hv A) (hw A)
  smul_mem' c v hv A := by simpa using Submodule.smul_mem _ c (hv A)

/-- A series has degree `D` exactly when each coefficient `v_A` has degree `D - δ A`. -/
@[simp]
theorem mem_gradeByCoeff {𝒱 : Γ → Submodule R V} {δ : H → Γ} {D : Γ}
    {v : NovikovSeries V H N} : v ∈ gradeByCoeff N 𝒱 δ D ↔ ∀ A, v.coeff A ∈ 𝒱 (D - δ A) :=
  Iff.rfl

section Projections

open DirectSum

variable {𝒱 : Γ → Submodule R V}

/-- Independence of the coefficient pieces implies independence in total degree. -/
theorem iSupIndep_gradeByCoeff (h𝒱 : iSupIndep 𝒱) (δ : H → Γ) :
    iSupIndep (gradeByCoeff N 𝒱 δ) := by
  intro k
  let W := fun i => ⨆ j, ⨆ (_ : j ≠ i), 𝒱 j
  have hle : ⨆ j, ⨆ (_ : j ≠ k), gradeByCoeff N 𝒱 δ j ≤ gradeByCoeff N W δ k :=
    iSup₂_le fun j hj v hv => mem_gradeByCoeff.mpr fun h =>
      Submodule.mem_iSup_of_mem (j - δ h) (Submodule.mem_iSup_of_mem
        (by simpa using hj : j - δ h ≠ k - δ h) (mem_gradeByCoeff.mp hv h))
  refine (Submodule.disjoint_def.mpr fun v hv hw => ?_).mono_right hle
  ext h
  rw [coeff_zero]
  exact Submodule.disjoint_def.mp (h𝒱 _) _ (mem_gradeByCoeff.mp hv h) (mem_gradeByCoeff.mp hw h)

variable [DecidableEq Γ] (𝒱) [Decomposition 𝒱] (δ : H → Γ) (k : Γ)

variable (N) in
/-- Projection onto total degree `k`, shifting the coefficient degree by the exponent degree. -/
def gradeProjCoeff : NovikovSeries V H N →ₗ[R] NovikovSeries V H N where
  toFun v := ⟨fun h => decompose 𝒱 (v.coeff h) (k - δ h), fun C =>
    (v.finite_lt C).subset fun h hh => ⟨fun hz => hh.1 (by simp [hz]), hh.2⟩⟩
  map_add' v w := by ext h; simp
  map_smul' c v := by ext h; simp [DirectSum.smul_apply]

/-- At each exponent the projection reads the corresponding shifted component. -/
@[simp]
theorem coeff_gradeProjCoeff (v : NovikovSeries V H N) (h : H) :
    (gradeProjCoeff N 𝒱 δ k v).coeff h = (decompose 𝒱 (v.coeff h) (k - δ h) : V) :=
  (rfl)

/-- The projected series has the specified total degree. -/
theorem gradeProjCoeff_mem_gradeByCoeff (v : NovikovSeries V H N) :
    gradeProjCoeff N 𝒱 δ k v ∈ gradeByCoeff N 𝒱 δ k := by
  refine mem_gradeByCoeff.mpr fun h => ?_
  rw [coeff_gradeProjCoeff]
  exact Subtype.property _

variable {𝒱 δ k}

/-- Projection fixes series of the prescribed degree and kills the other degrees. -/
theorem gradeProjCoeff_of_mem_gradeByCoeff {j : Γ} {v : NovikovSeries V H N}
    (hv : v ∈ gradeByCoeff N 𝒱 δ j) (k : Γ) :
    gradeProjCoeff N 𝒱 δ k v = if j = k then v else 0 := by
  ext h
  rw [coeff_gradeProjCoeff]
  split_ifs with hj
  · subst k
    exact decompose_of_mem_same 𝒱 (mem_gradeByCoeff.mp hv h)
  · rw [coeff_zero]
    exact decompose_of_mem_ne 𝒱 (mem_gradeByCoeff.mp hv h) (by simpa using hj)

/-- Equality of all total components determines the series. -/
theorem ext_gradeProjCoeff (𝒱 : Γ → Submodule R V) [Decomposition 𝒱] (δ : H → Γ)
    {v w : NovikovSeries V H N}
    (h : ∀ k, gradeProjCoeff N 𝒱 δ k v = gradeProjCoeff N 𝒱 δ k w) : v = w := by
  ext a
  apply (decompose 𝒱).injective
  ext i
  have he := congrArg (fun x => x.coeff a) (h (i + δ a))
  rw [coeff_gradeProjCoeff, coeff_gradeProjCoeff, add_sub_cancel_right] at he
  exact he

/-- Iterated projections agree on the diagonal and vanish off it. -/
@[simp]
theorem gradeProjCoeff_gradeProjCoeff (𝒱 : Γ → Submodule R V) [Decomposition 𝒱]
    (δ : H → Γ) (k j : Γ) (v : NovikovSeries V H N) :
    gradeProjCoeff N 𝒱 δ k (gradeProjCoeff N 𝒱 δ j v) =
      if j = k then gradeProjCoeff N 𝒱 δ j v else 0 :=
  gradeProjCoeff_of_mem_gradeByCoeff (gradeProjCoeff_mem_gradeByCoeff 𝒱 δ j v) k

/-- A finite sum over any set containing all active total degrees recovers the series. -/
theorem sum_gradeProjCoeff_eq_self {s : Finset Γ} {v : NovikovSeries V H N}
    (hs : ∀ k, gradeProjCoeff N 𝒱 δ k v ≠ 0 → k ∈ s) :
    ∑ k ∈ s, gradeProjCoeff N 𝒱 δ k v = v := by
  apply ext_gradeProjCoeff 𝒱 δ
  intro j
  rw [map_sum]
  by_cases hj : gradeProjCoeff N 𝒱 δ j v = 0
  · simp [hj]
  · simp [hs j hj]

/-- A series belongs to the algebraic sum exactly when only finitely many of its total
components are nonzero. -/
theorem mem_iSup_gradeByCoeff_iff_finite_gradeProjCoeff {v : NovikovSeries V H N} :
    v ∈ ⨆ k, gradeByCoeff N 𝒱 δ k ↔ {k | gradeProjCoeff N 𝒱 δ k v ≠ 0}.Finite := by
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · refine Submodule.iSup_induction
      (motive := fun w => {k | gradeProjCoeff N 𝒱 δ k w ≠ 0}.Finite) _ hv
      (fun j w hw => (Set.finite_singleton j).subset ?_) (by simp) ?_
    · intro k hk
      by_contra h
      exact hk (by rw [gradeProjCoeff_of_mem_gradeByCoeff hw, ite_eq_right (Ne.symm h)])
    · intro x y hx hy
      simp only [map_add]
      exact (hx.union hy).subset (Function.support_add
        (fun k => gradeProjCoeff N 𝒱 δ k x) (fun k => gradeProjCoeff N 𝒱 δ k y))
  · rw [← sum_gradeProjCoeff_eq_self (𝒱 := 𝒱) (δ := δ) (v := v) (s := hv.toFinset)
      (fun _ hk => hv.mem_toFinset.mpr hk)]
    exact Submodule.sum_mem _ fun k _ => Submodule.mem_iSup_of_mem k
      (gradeProjCoeff_mem_gradeByCoeff 𝒱 δ k v)

end Projections

/-- For `R` itself concentrated in degree `0`, the series of degree `D` are those supported on
the exponents of degree `D`, the pieces `TauCeti.NovikovSeries.gradeBy` of the Novikov ring. -/
theorem gradeByCoeff_ite_eq_gradeBy [DecidableEq Γ] (δ : H → Γ) (D : Γ) :
    gradeByCoeff N (fun k => if k = 0 then ⊤ else ⊥ : Γ → Submodule R R) δ D =
      gradeBy R N δ D := by
  ext v
  simp only [mem_gradeByCoeff, mem_gradeBy_iff, Set.subset_def, mem_support, Set.mem_preimage,
    Set.mem_singleton_iff, sub_eq_zero]
  refine forall_congr' fun A => ?_
  by_cases hA : D = δ A
  · simp [hA]
  · simp [hA, Ne.symm hA]

/-- The monomial `e^h v` has degree `D` exactly when its coefficient `v` has degree `D - δ h`. -/
theorem single_mem_gradeByCoeff_iff {𝒱 : Γ → Submodule R V} {δ : H → Γ} {D : Γ} {h : H}
    {v : V} : (single h v : NovikovSeries V H N) ∈ gradeByCoeff N 𝒱 δ D ↔ v ∈ 𝒱 (D - δ h) := by
  refine ⟨fun hv => by simpa using hv h, fun hv A => ?_⟩
  rcases eq_or_ne A h with rfl | hA
  · simpa using hv
  · simp [coeff_single_of_ne hA]

/-- **A homogeneous monomial has exactly one degree.** If the pieces `𝒱` are pairwise disjoint
and `v ≠ 0` has degree `j`, the monomial `e^h v` has degree `D` exactly when `D = j + δ h`. -/
theorem single_mem_gradeByCoeff_iff_of_mem {𝒱 : Γ → Submodule R V}
    (h𝒱 : Pairwise (Disjoint on 𝒱)) {δ : H → Γ} {D j : Γ} {h : H} {v : V} (hv : v ∈ 𝒱 j)
    (hv₀ : v ≠ 0) :
    (single h v : NovikovSeries V H N) ∈ gradeByCoeff N 𝒱 δ D ↔ D = j + δ h := by
  rw [single_mem_gradeByCoeff_iff, ← sub_eq_iff_eq_add]
  refine ⟨fun hD => ?_, fun hD => hD ▸ hv⟩
  by_contra hne
  exact hv₀ (Submodule.disjoint_def.1 (h𝒱 hne) v hD hv)

/-- **Pushforwards preserve degrees.** If the coefficient map `ρ : V →+ W` sends each piece
`𝒱 k` into `𝒲 k`, and the exponent map `φ` carries the degree `δ` to `δ'`, then the pushforward
`TauCeti.NovikovSeries.map ρ φ hφ` sends the series of degree `D` to series of degree `D`: its
coefficient at `h'` is a finite sum of images of coefficients at exponents `h` with
`δ h = δ' h'`. -/
theorem map_mem_gradeByCoeff {H' W : Type*} [AddZeroClass H'] {N' : H' →+ ℝ} [AddCommMonoid W]
    [Module R W] {𝒱 : Γ → Submodule R V} {𝒲 : Γ → Submodule R W} {ρ : V →+ W}
    (hρ : ∀ k, ∀ v ∈ 𝒱 k, ρ v ∈ 𝒲 k) {φ : H →+ H'} (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h)
    {δ : H → Γ} {δ' : H' → Γ} (hδ : ∀ h, δ' (φ h) = δ h) {D : Γ} {v : NovikovSeries V H N}
    (hv : v ∈ gradeByCoeff N 𝒱 δ D) : map ρ φ hφ v ∈ gradeByCoeff N' 𝒲 δ' D := fun h' => by
  rw [coeff_map]
  refine finsum_mem_induction (· ∈ 𝒲 (D - δ' h')) (zero_mem _) (fun _ _ => add_mem)
    fun h hh => ?_
  rw [← mem_singleton_iff.1 hh, hδ]
  exact hρ _ _ (hv h)

variable (deg : ι → Γ) {𝒱 : Γ → Submodule R V} {δ : H → Γ} in
/-- The exponent degrees in a homogeneous series of degree `k` are among the differences
`-deg i + k` when each coefficient piece is contained in the span of the corresponding
vectors `x i`. The family need not be finite or independent. -/
theorem image_support_subset_of_mem_gradeByCoeff (x : ι → V)
    (hspan : ∀ j, 𝒱 j ≤ Submodule.span R (x '' {i | deg i = j})) {k : Γ} {v : NovikovSeries V H N}
    (hv : v ∈ gradeByCoeff N 𝒱 δ k) :
    δ '' v.support ⊆ range (fun i => -deg i + k) := by
  rintro _ ⟨A, hA, rfl⟩
  by_contra hn
  have he : {i | deg i = k - δ A} = ∅ := by
    refine eq_empty_of_forall_notMem fun i hi => hn ⟨i, ?_⟩
    exact neg_add_eq_iff_eq_add.mpr (eq_sub_iff_add_eq.mp hi).symm
  have hm := hspan _ (mem_gradeByCoeff.mp hv A)
  rw [he, image_empty, Submodule.span_empty, Submodule.mem_bot] at hm
  exact mem_support.mp hA hm

end GradeByCoeff

end NovikovSeries

end TauCeti
