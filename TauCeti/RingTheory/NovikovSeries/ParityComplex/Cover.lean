/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovSeries.Equiv
public import TauCeti.RingTheory.NovikovSeries.FiniteIndex
public import TauCeti.RingTheory.NovikovSeries.ParityComplex.Torsion
public import TauCeti.RingTheory.NovikovSeries.ReidemeisterTorsion

/-!
# The parity complex of a finite cover

Let `D` be an index-graded matrix of Novikov series on the deck group `H` of an abelian covering,
for an even index character `ψ : H →+ ℤ` and a deck transformation `g` whose index divides every
index, and let `parityComplex ψ g deg D` be its finite parity complex over the Novikov series on
`K = ker ψ` (`TauCeti.NovikovSeries.parityComplex`). A subgroup `H'` of finite index of `H` is the
deck group of the covering over an intermediate finite cover, whose sheets are the cosets
`H ⧸ H'`. This file constructs the Floer–Novikov matrix of that finite cover and identifies its
parity complex and its torsion.

**The lift.** Along a basis `β` of `Nov(R, H, N)` over the Novikov series on `H'`, the lift of `D`
(`TauCeti.NovikovSeries.coverMatrix`) has the generators `(i, q)` of the cover, a generator `i`
on the sheet `q`, and the entry at `(i, a)`, `(k, b)` the coordinate at `β b` of `D i k * β a`.
For the monomial basis `e^(s q)` of coset representatives
(`TauCeti.NovikovSeries.cosetBasis`), its coefficient at a deck transformation `h` of the cover is
`(D i k).coeff (s b + h - s a)` (`TauCeti.NovikovSeries.coeff_leftMulMatrix_cosetBasis`): it
counts the trajectories from the lift `e^(s a) · i` to the lift `e^h · e^(s b) · k`. The lift is
multiplicative (`TauCeti.NovikovSeries.coverMatrix_mul`), so it squares to zero with `D`, and when
the representatives have index `0` its entries have the degrees of the entries of `D` for the
restriction of `ψ` to `H'` (`TauCeti.NovikovSeries.coverMatrix_mem_gradeBy`).

**Its parity matrix.** Suppose `g ∈ H'`. Then every coset of `H'` meets `K`, and the inclusion of
`K` identifies the cosets of `K' = H' ∩ K` in `K` with the sheets
(`AddMonoidHom.kerQuotientEquiv`). Choose representatives `t q ∈ K` of the cosets of `K'` and use
them as representatives of the sheets. The cover has the index character `ψ` restricted to `H'`
and the generator `g`, and its parity complex lives over the Novikov series on the deck
transformations of index `0` of the cover, which are the elements of `K'`
(`TauCeti.NovikovSeries.coverKerEquiv`). Read there, the parity matrix of the lift of `D` is the
lift of the parity matrix of `D` along the monomial basis `e^(t q)` of the Novikov series on `K`
over those on `K'` (`TauCeti.NovikovSeries.map_domCongr_parityMatrix_coverMatrix`): moving to
degree `0` by the deck monomial `e^(-(d / ψ g) g)` commutes with taking coordinates on the sheets,
because `g` is a deck transformation of the cover and the representatives have index `0`.

**Its torsion.** The parity complex of the cover is therefore the restriction of scalars of the
parity complex of `D` from the Novikov series on `K` to those on `K'`, based by the products of
the generators with the basis `e^(t q)`. When `H` is finitely generated, the coefficients form a
Noetherian domain and `H'` contains the torsion subgroup of `H`, its componentwise torsion is the
norm of the parity torsion of `D` (`TauCeti.NovikovSeries.fractionNorm_parityComplexTorsion`),
by the norm formula for restriction of scalars
(`TauCeti.NovikovSeries.fractionNorm_componentwiseParityTorsion_of_torsion_le`). Here the
generators of each parity of the cover are enumerated generator by generator, each followed by
its sheets (`TauCeti.NovikovSeries.coverGeneratorEquiv`). As in Hutchings's treatment of finite
cyclic covers, this computes the torsion of the Floer–Novikov complex of a finite cover from the
torsion downstairs, componentwise, so that partially acyclic complexes are kept track of.

## Main definitions

* `TauCeti.NovikovSeries.coverMatrix`: the lift of a matrix of Novikov series to a finite cover.
* `TauCeti.NovikovSeries.coverKerEquiv`: the deck transformations of index `0` of the cover are
  those of `H ∩ ker ψ`.
* `TauCeti.NovikovSeries.coverParityComplex`: the parity complex of the cover.
* `TauCeti.NovikovSeries.coverGeneratorEquiv`: the enumeration of the generators of the cover of
  a given parity.

## Main results

* `TauCeti.NovikovSeries.coverMatrix_mul`: the lift is multiplicative.
* `TauCeti.NovikovSeries.coverMatrix_mem_gradeBy`: the lift is index-graded for the cover.
* `TauCeti.NovikovSeries.map_domCongr_parityMatrix_coverMatrix`: the parity matrix of the lift is
  the lift of the parity matrix.
* `TauCeti.NovikovSeries.fractionNorm_parityComplexTorsion`: the norm of the parity torsion is the
  componentwise torsion of the parity complex of the cover.

## References

* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  Section 3.4, Lemma 3.5 and Proposition 3.6 (torsion under finite cyclic covers).
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), §2 (the two-periodic Floer–Novikov complex).
-/

public section

noncomputable section

open Matrix

namespace TauCeti.NovikovSeries

section CoverMatrix

variable {R H : Type*} [CommRing R] [AddCommGroup H] {N : H →+ ℝ} {K : AddSubgroup H}
  {ι κ : Type*} [Fintype κ] [DecidableEq κ]

variable (β : Module.Basis κ (NovikovSeries R K (N.comp K.subtype)) (NovikovSeries R H N))
  (D : Matrix ι ι (NovikovSeries R H N))

/-- The **lift to a cover** of a matrix `D` of Novikov series on `H`, read by rows, along a basis
`β` of `Nov(R, H, N)` over the Novikov series on a subgroup `K`: the matrix over
`Nov(R, K, N|K)` on the generators `(i, a)`, a generator `i` on the sheet `a`, whose entry at
`(i, a)`, `(k, b)` is the coordinate at `β b` of `D i k * β a`. -/
def coverMatrix : Matrix (ι × κ) (ι × κ) (NovikovSeries R K (N.comp K.subtype)) :=
  Matrix.of fun j l ↦ Algebra.leftMulMatrix β (D j.1 l.1) l.2 j.2

@[simp]
theorem coverMatrix_apply (i k : ι) (a b : κ) :
    coverMatrix β D (i, a) (k, b) = Algebra.leftMulMatrix β (D i k) b a :=
  (rfl)

/-- The lift to a cover is multiplicative. -/
theorem coverMatrix_mul [Fintype ι] (D' : Matrix ι ι (NovikovSeries R H N)) :
    coverMatrix β (D * D') = coverMatrix β D * coverMatrix β D' := by
  refine Matrix.ext fun ⟨i, a⟩ ⟨k, c⟩ ↦ ?_
  simp only [coverMatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type, map_sum,
    Matrix.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  -- Multiplication matrices commute, which turns the product of the transposed blocks around.
  rw [mul_comm (D i l), _root_.map_mul, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _

/-- The lift to a cover of a matrix squaring to zero squares to zero. -/
theorem coverMatrix_mul_self_eq_zero [Fintype ι] (hDD : D * D = 0) :
    coverMatrix β D * coverMatrix β D = 0 := by
  rw [← coverMatrix_mul, hDD]
  exact Matrix.ext fun ⟨i, a⟩ ⟨k, b⟩ ↦ by simp

end CoverMatrix

section CosetBasis

variable {R H : Type*} [CommRing R] [AddCommGroup H] {N : H →+ ℝ} {K : AddSubgroup H}
  [K.FiniteIndex] [Fintype (H ⧸ K)] [DecidableEq (H ⧸ K)] {ι : Type*} {s : H ⧸ K → H}
  {hs : ∀ q, (s q : H ⧸ K) = q} {D : Matrix ι ι (NovikovSeries R H N)}

/-- If the coset representatives have index `0`, the lift of a matrix whose entry `D i k` has
`ψ`-degree `deg i + 1 - deg k` has the same degrees for the restriction of `ψ` to the cover, each
generator `(i, q)` of the cover having the degree of `i`. -/
theorem coverMatrix_mem_gradeBy {ψ : H →+ ℤ} (hs₀ : ∀ q, ψ (s q) = 0) {deg : ι → ℤ}
    (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k)) (j l : ι × (H ⧸ K)) :
    coverMatrix (cosetBasis K s hs) D j l ∈
      gradeBy R (N.comp K.subtype) (ψ.comp K.subtype) (deg j.1 + 1 - deg l.1) := by
  obtain ⟨i, a⟩ := j
  obtain ⟨k, b⟩ := l
  rw [mem_gradeBy_iff]
  intro h hh
  rw [mem_support, coverMatrix_apply, coeff_leftMulMatrix_cosetBasis] at hh
  simpa [hs₀] using mem_gradeBy_iff.1 (hD i k) (mem_support.2 hh)

end CosetBasis

section Cover

variable {R H : Type*} [CommRing R] [AddCommGroup H] {N : H →+ ℝ} (ψ : H →+ ℤ)
  (H' : AddSubgroup H)

/-- The deck transformations of index `0` of the cover with deck group `H'`, the kernel of the
restriction of `ψ` to `H'`, are the elements of `ker ψ` lying in `H'`. -/
def coverKerEquiv : (ψ.comp H'.subtype).ker ≃+ H'.addSubgroupOf ψ.ker where
  toFun x := ⟨⟨x.val, AddMonoidHom.mem_ker.2 (AddMonoidHom.mem_ker.1 x.property)⟩,
    AddSubgroup.mem_addSubgroupOf.2 x.val.property⟩
  invFun y := ⟨⟨y.val, AddSubgroup.mem_addSubgroupOf.1 y.property⟩,
    AddMonoidHom.mem_ker.2 (AddMonoidHom.mem_ker.1 y.val.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem coe_coe_coverKerEquiv (x : (ψ.comp H'.subtype).ker) :
    ((coverKerEquiv ψ H' x : ψ.ker) : H) = ((x : H') : H) :=
  (rfl)

@[simp]
theorem coe_coe_coverKerEquiv_symm (y : H'.addSubgroupOf ψ.ker) :
    (((coverKerEquiv ψ H').symm y : H') : H) = ((y : ψ.ker) : H) :=
  (rfl)

/-- `coverKerEquiv` preserves the periods, so it identifies the Novikov series on the two groups
(`TauCeti.NovikovSeries.domCongr`). -/
theorem exists_period_rescale_coverKerEquiv :
    ∃ c > 0, ∀ x, ((N.comp ψ.ker.subtype).comp (H'.addSubgroupOf ψ.ker).subtype)
      (coverKerEquiv ψ H' x) = c * ((N.comp H'.subtype).comp (ψ.comp H'.subtype).ker.subtype) x :=
  ⟨1, one_pos, fun x ↦ by simp⟩

end Cover

section ParityMatrix

variable {R H : Type*} [CommRing R] [AddCommGroup H] {N : H →+ ℝ} (ψ : H →+ ℤ) {g : H}
  (hg : ∀ h, ψ g ∣ ψ h) (H' : AddSubgroup H) (hgH' : g ∈ H') [H'.FiniteIndex]
  [Fintype (H ⧸ H')] [DecidableEq (H ⧸ H')] {t : ψ.ker ⧸ H'.addSubgroupOf ψ.ker → ψ.ker}
  (ht : ∀ q, (t q : ψ.ker ⧸ H'.addSubgroupOf ψ.ker) = q) {ι : Type*} (deg : ι → ℤ)
  (D : Matrix ι ι (NovikovSeries R H N))

/-- **The parity matrix of the lift is the lift of the parity matrix.** Let `H'` be a subgroup of
finite index containing `g`, and let `t q ∈ ker ψ` represent the cosets of `H' ∩ ker ψ`, hence the
sheets `H ⧸ H'` (`AddMonoidHom.kerQuotientEquiv`). The parity matrix of the lift of `D` along the
monomial basis `e^(t q)`, for the index character `ψ` restricted to `H'` and the generator `g`,
read over the Novikov series on `H' ∩ ker ψ` (`TauCeti.NovikovSeries.coverKerEquiv`), is the lift of
the parity matrix of `D` along the monomial basis `e^(t q)` of the Novikov series on `ker ψ` over
those on `H' ∩ ker ψ`. -/
theorem map_domCongr_parityMatrix_coverMatrix :
    (parityMatrix (ψ.comp H'.subtype) ⟨g, hgH'⟩ (fun j ↦ deg j.1)
        (coverMatrix (cosetBasis H' _ (ψ.mk_kerQuotientEquiv_symm hg H' hgH' ht)) D)).map
        (domCongr R (coverKerEquiv ψ H') (exists_period_rescale_coverKerEquiv ψ H')) =
      coverMatrix ((cosetBasis (H'.addSubgroupOf ψ.ker) t ht).reindex
        (ψ.kerQuotientEquiv hg H' hgH').toEquiv) (parityMatrix ψ g deg D) := by
  refine Matrix.ext fun ⟨i, a⟩ ⟨k, b⟩ ↦ ?_
  ext x
  simp only [Matrix.map_apply, coeff_domCongr, parityMatrix_apply, coeff_shiftToKer,
    coverMatrix_apply, Algebra.leftMulMatrix_eq_repr_mul, Module.Basis.repr_reindex_apply,
    Module.Basis.reindex_apply, coeff_cosetBasis_repr, cosetBasis_apply, coeff_mul_single,
    mul_one]
  -- Both sides are the coefficient of `D i k` at `t b + (d / ψ g) g + x - t a`.
  congr 1
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, AddSubgroup.coe_zsmul,
    AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, coe_coe_coverKerEquiv_symm,
    sub_eq_add_neg]
  ac_rfl

end ParityMatrix

section Torsion

variable {R H : Type*} [CommRing R] [AddCommGroup H] {N : H →+ ℝ} (ψ : H →+ ℤ) {g : H}
  (hg : ∀ h, ψ g ∣ ψ h) (hψ : ∀ h, Even (ψ h)) (H' : AddSubgroup H) (hgH' : g ∈ H')
  [Fintype (H ⧸ H')] {t : ψ.ker ⧸ H'.addSubgroupOf ψ.ker → ψ.ker}
  (ht : ∀ q, (t q : ψ.ker ⧸ H'.addSubgroupOf ψ.ker) = q) {ι : Type*} [Fintype ι]
  {deg : ι → ℤ} {D : Matrix ι ι (NovikovSeries R H N)}
  (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k)) (hDD : D * D = 0)

/-- The enumeration of the generators `(i, q)` of the cover of a given parity: the generators `i`
of that parity enumerated by `Fintype.equivFin`, each followed by the sheets `q`. -/
def coverGeneratorEquiv (a : ZMod 2) :
    {j : ι × (H ⧸ H') // ((deg j.1 : ℤ) : ZMod 2) = a} ≃
      Fin (Fintype.card {i // ((deg i : ℤ) : ZMod 2) = a} * Fintype.card (H ⧸ H')) :=
  (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun i : ι ↦ ((deg i : ℤ) : ZMod 2) = a)).trans
    (((Fintype.equivFin _).prodCongr (Fintype.equivFin _)).trans finProdFinEquiv)

@[simp]
theorem coe_coverGeneratorEquiv_symm_finProdFinEquiv (a : ZMod 2)
    (x : Fin (Fintype.card {i // ((deg i : ℤ) : ZMod 2) = a})) (q : Fin (Fintype.card (H ⧸ H'))) :
    ((coverGeneratorEquiv H' a).symm (finProdFinEquiv (x, q)) : ι × (H ⧸ H')) =
      (((Fintype.equivFin {i // ((deg i : ℤ) : ZMod 2) = a}).symm x : ι),
        (Fintype.equivFin _).symm q) := by
  simp [coverGeneratorEquiv, Equiv.prodSubtypeFstEquivSubtypeProd]

variable [H'.FiniteIndex] [DecidableEq (H ⧸ H')]

/-- The **parity complex of the finite cover** with deck group `H'`: the parity complex of the lift
of `D` along the monomial basis `e^(t q)` of the sheets `q ∈ H ⧸ H'`, whose representatives
`t q` have index `0`, for the index character `ψ` restricted to `H'` and the generator `g`. It is
a two-periodic complex over the Novikov series on the deck transformations of index `0` of the
cover. -/
abbrev coverParityComplex :=
  parityComplex (ψ.comp H'.subtype) ⟨g, hgH'⟩ (fun j : ι × (H ⧸ H') ↦ deg j.1)
    (coverMatrix (cosetBasis H' _ (ψ.mk_kerQuotientEquiv_symm hg H' hgH' ht)) D) (fun h ↦ hg h)
    (fun h ↦ hψ h) (coverMatrix_mem_gradeBy (fun _ ↦ AddMonoidHom.mem_ker.1 (t _).property) hD)
    (coverMatrix_mul_self_eq_zero _ _ hDD)

omit [H'.FiniteIndex] in
/-- In the bases of generators enumerated by `coverGeneratorEquiv`, the graded complex of the lift
of the parity matrix of `D` along a basis `β` has the differentials of the restriction of scalars of
the parity complex of `D`, based by the products of its generators with the vectors of `β`. -/
private theorem toMatrix_gradedMatrixComplex_coverMatrix_d
    (β : Module.Basis (H ⧸ H') (NovikovSeries R (H'.addSubgroupOf ψ.ker)
      ((N.comp ψ.ker.subtype).comp (H'.addSubgroupOf ψ.ker).subtype))
      (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)))
    (hdeg : ∀ j l, coverMatrix β (parityMatrix ψ g deg D) j l ≠ 0 →
      ((deg l.1 : ℤ) : ZMod 2) = (deg j.1 : ZMod 2) + 1)
    (hsq : coverMatrix β (parityMatrix ψ g deg D) * coverMatrix β (parityMatrix ψ g deg D) = 0)
    (a : ZMod 2) :
    LinearMap.toMatrix
        ((gradedMatrixComplexBasis _ _ hdeg hsq a).reindex (coverGeneratorEquiv H' a))
        ((gradedMatrixComplexBasis _ _ hdeg hsq (a + 1)).reindex (coverGeneratorEquiv H' (a + 1)))
        ((gradedMatrixComplex _ _ hdeg hsq).d a (a + 1)).hom =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.comp _ _ _ _ _
        ((LinearMap.toMatrix
          ((gradedMatrixComplexBasis _ _ _ _ a).reindex (Fintype.equivFin _))
          ((gradedMatrixComplexBasis _ _ _ _ (a + 1)).reindex (Fintype.equivFin _))
          ((parityComplex ψ g deg D hg hψ hD hDD).d a (a + 1)).hom).map
          (Algebra.leftMulMatrix (β.reindex (Fintype.equivFin _))))) := by
  refine Matrix.ext fun r s ↦ ?_
  obtain ⟨⟨r₁, r₂⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨s₁, s₂⟩, rfl⟩ := finProdFinEquiv.surjective s
  rw [toMatrix_gradedMatrixComplex_d_reindex_apply (σ := coverGeneratorEquiv H')]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.comp_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
    Module.Basis.repr_reindex_apply, Module.Basis.reindex_apply]
  rw [toMatrix_gradedMatrixComplex_d_reindex_apply (σ := fun a ↦ Fintype.equivFin _),
    coe_coverGeneratorEquiv_symm_finProdFinEquiv, coe_coverGeneratorEquiv_symm_finProdFinEquiv,
    coverMatrix_apply, Algebra.leftMulMatrix_eq_repr_mul]

variable [IsDomain R] [IsNoetherianRing R] [AddGroup.FG H]
  (QA QB : Type*) [CommRing QA] [CommRing QB]
  [Algebra (NovikovSeries R (H'.addSubgroupOf ψ.ker)
    ((N.comp ψ.ker.subtype).comp (H'.addSubgroupOf ψ.ker).subtype)) QA]
  [IsFractionRing (NovikovSeries R (H'.addSubgroupOf ψ.ker)
    ((N.comp ψ.ker.subtype).comp (H'.addSubgroupOf ψ.ker).subtype)) QA]
  [Algebra (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) QB]
  [IsFractionRing (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) QB]
  [Algebra QA QB] [Algebra (NovikovSeries R (H'.addSubgroupOf ψ.ker)
    ((N.comp ψ.ker.subtype).comp (H'.addSubgroupOf ψ.ker).subtype)) QB]
  [IsScalarTower (NovikovSeries R (H'.addSubgroupOf ψ.ker)
    ((N.comp ψ.ker.subtype).comp (H'.addSubgroupOf ψ.ker).subtype)) QA QB]
  [IsScalarTower (NovikovSeries R (H'.addSubgroupOf ψ.ker)
    ((N.comp ψ.ker.subtype).comp (H'.addSubgroupOf ψ.ker).subtype))
    (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) QB]
  [IsArtinianRing QA] [IsReduced QA] [IsArtinianRing QB] [IsReduced QB]

/-- **The torsion of a finite cover is the norm of the torsion.** Let `H` be finitely generated,
`R` a Noetherian domain and `H'` a subgroup of finite index of `H` containing `g` and the torsion
subgroup of `H`. Let `QA` and `QB` be the total rings of fractions of the Novikov series on
`H' ∩ ker ψ` and on `ker ψ`, reduced and Artinian. Then the norm of the parity torsion of `D` is
the componentwise torsion, in `QA`, of the parity complex of the finite cover with deck group `H'`
(`TauCeti.NovikovSeries.coverParityComplex`), read over the Novikov series on `H' ∩ ker ψ`
through `TauCeti.NovikovSeries.coverKerEquiv`, in the bases of generators enumerated generator by
generator, each followed by its sheets. In particular a field component of the torsion of the cover
vanishes exactly when the component of the parity torsion of `D` above it does. -/
theorem fractionNorm_parityComplexTorsion (htor : AddCommGroup.torsion H ≤ H') :
    Algebra.fractionNorm (NovikovSeries R (H'.addSubgroupOf ψ.ker)
          ((N.comp ψ.ker.subtype).comp (H'.addSubgroupOf ψ.ker).subtype))
        (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) QA QB
        (parityComplexTorsion ψ g deg D hg hψ hD hDD QB) =
      (coverParityComplex ψ hg hψ H' hgH' ht hD hDD).componentwiseParityTorsion
        (fun a ↦ (gradedMatrixComplexBasis _ _ _ _ a).reindex (coverGeneratorEquiv H' a))
        ((algebraMap _ QA).comp (domCongr R (coverKerEquiv ψ H')
          (exists_period_rescale_coverKerEquiv ψ H')).toRingEquiv.toRingHom) := by
  have : AddGroup.FG ψ.ker := by
    have : Module.Finite ℤ H := Module.Finite.iff_addGroup_fg.2 ‹_›
    exact (AddGroup.fg_iff_addSubgroup_fg _).2 (by
      simpa using (Submodule.fg_iff_addSubgroup_fg ψ.ker.toIntSubmodule).1
        (IsNoetherian.noetherian _))
  have hK : AddCommGroup.torsion ψ.ker ≤ H'.addSubgroupOf ψ.ker := fun x hx ↦
    AddSubgroup.mem_addSubgroupOf.2 (htor (ψ.ker.subtype.isOfFinAddOrder hx))
  set β := (cosetBasis (R := R) (N := N.comp ψ.ker.subtype) (H'.addSubgroupOf ψ.ker) t ht).reindex
    (ψ.kerQuotientEquiv hg H' hgH').toEquiv
  have hP := map_domCongr_parityMatrix_coverMatrix (R := R) ψ hg H' hgH' ht deg D
  -- The lift of the parity matrix of `D` along `β` is the parity matrix of the cover, read over
  -- the Novikov series on `H' ∩ ker ψ`; so it is graded by the parities and squares to zero.
  have hdeg : ∀ j l, coverMatrix β (parityMatrix ψ g deg D) j l ≠ 0 →
      ((deg l.1 : ℤ) : ZMod 2) = (deg j.1 : ZMod 2) + 1 := by
    rw [← hP]
    exact gradedMatrix_degree_map (intCast_deg_eq_add_one_of_parityMatrix_ne_zero
      (ψ := ψ.comp H'.subtype) (g := ⟨g, hgH'⟩) (fun h ↦ hψ h)
      (coverMatrix_mem_gradeBy (fun _ ↦ AddMonoidHom.mem_ker.1 (t _).property) hD)) (map_zero _)
  have hsq := coverMatrix_mul_self_eq_zero β _ (parityMatrix_mul_self_eq_zero hg hD hDD)
  -- Change the coefficients of the parity complex of the cover along `coverKerEquiv`, to the
  -- graded complex of this lift; then apply the norm formula for restriction of scalars.
  rw [← HomologicalComplex.componentwiseParityTorsion_eq_of_toMatrix_eq
    (C' := gradedMatrixComplex (fun j : ι × (H ⧸ H') ↦ ((deg j.1 : ℤ) : ZMod 2)) _ hdeg hsq)
    (c' := fun a ↦ (gradedMatrixComplexBasis _ _ _ _ a).reindex (coverGeneratorEquiv H' a)) _
    (fun i j ↦ ?_), parityComplexTorsion_def]
  · exact fractionNorm_componentwiseParityTorsion_of_torsion_le R (N.comp ψ.ker.subtype) QA QB hK
      (β.reindex (Fintype.equivFin _)) (C := parityComplex ψ g deg D hg hψ hD hDD)
      (D := gradedMatrixComplex (fun j : ι × (H ⧸ H') ↦ ((deg j.1 : ℤ) : ZMod 2)) _ hdeg hsq)
      (toMatrix_gradedMatrixComplex_coverMatrix_d ψ hg hψ H' hD hDD β hdeg hsq)
  · refine Matrix.ext fun r s ↦ ?_
    rw [Matrix.map_apply,
      toMatrix_gradedMatrixComplex_d_reindex_apply (σ := coverGeneratorEquiv H'),
      toMatrix_gradedMatrixComplex_d_reindex_apply (σ := coverGeneratorEquiv H'), ← hP,
      Matrix.map_apply]
    simp

end Torsion

end TauCeti.NovikovSeries
