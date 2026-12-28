/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Map
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Generators

/-!
# Change of coefficients for the symmetric functions

A ring homomorphism `f : R →+* S` of commutative semirings changes the coefficients of the
symmetric functions: applying `MvPolynomial.map f` to every member of a compatible family of
symmetric polynomials gives a compatible family over `S`. This file constructs the resulting
`f`-semilinear map in each degree and the ring homomorphism `Λ_R →+* Λ_S`, and proves that they
commute with the specializations to finite alphabets, fix the Schur, elementary, complete and
power-sum symmetric functions, and commute with polynomial evaluation at the elementary symmetric
functions. For commutative rings `R` and `S`, they act on Schur coordinates by `f` and commute with
the inverse of the free generation by the elementary symmetric functions. The naturality of the
complete homogeneous symmetric functions and of `ω` is in
`TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Omega`.

Since the Schur functions of degree `n` are a basis of the symmetric functions of degree `n` over
every commutative ring and are fixed by the change of coefficients, the symmetric functions of
degree `n` over `S` coming from `R` are exactly those whose Schur coordinates come from `R`
(`TauCeti.mem_range_stableSymmetricMap_iff`); a symmetric function over `S` comes from `R` exactly
when each of its homogeneous components does (`TauCeti.SymmetricFunction.mem_range_map_iff`). For
the inclusion `ℤ → ℂ`, which is injective, this identifies the integral symmetric functions of
degree `n` with the lattice of integral Schur coordinates among the complex ones, which is how
virtual characters of the symmetric groups are matched with `Λ_ℤ` under the Frobenius
characteristic.

## Main definitions

* `TauCeti.stableSymmetricLift φ hφ hφ'`: the semilinear map of symmetric functions applying, in
  each finite alphabet `Fin d`, a semilinear map `φ d` of polynomials that preserves the symmetric
  homogeneous polynomials and commutes with setting the last variable to zero.
* `TauCeti.stableSymmetricMap f n`: the change of coefficients along `f` for the symmetric
  functions of degree `n`, an `f`-semilinear map.
* `TauCeti.SymmetricFunction.map f`: the ring homomorphism `Λ_R →+* Λ_S` changing coefficients
  along `f`.

## Main results

* `TauCeti.SymmetricFunction.specialization_map`: changing coefficients and then specializing to
  `d` variables is specializing and then changing the coefficients of the polynomial.
* `TauCeti.stableSchurBasis_repr_stableSymmetricMap`: over commutative rings, the Schur
  coordinates of the image of a symmetric function of degree `n` are the images of its Schur
  coordinates.
* `TauCeti.stableSymmetricMap_eq_sum_smul_stableSchur_of_repr`: for a commutative semiring `A` that
  embeds in a commutative ring `S`, if the Schur coordinates over `S` of a symmetric function
  defined over `A` come from `A`, then its Schur expansion with these coefficients holds over every
  commutative semiring that `A` maps to.
* `TauCeti.mem_range_stableSymmetricMap_iff`: over commutative rings, a symmetric function of
  degree `n` over `S` comes from `R` exactly when its Schur coordinates lie in the range of `f`.
* `TauCeti.SymmetricFunction.mem_range_map_iff`: a symmetric function over `S` comes from `R`
  exactly when each of its homogeneous components does.
* `TauCeti.SymmetricFunction.map_injective`: the change of coefficients is injective when `f` is.
* `TauCeti.SymmetricFunction.map_surjective`: over commutative rings, the change of coefficients is
  surjective when `f` is.
* `TauCeti.SymmetricFunction.schurBasis_repr_map`: over commutative rings, the change of
  coefficients along `f` acts on Schur coordinates by `f`.
* `TauCeti.SymmetricFunction.schurBasis_repr_nonneg_of_repr_map_eq_natCast`: a Schur coordinate of a
  symmetric function over `ℤ` is nonnegative when it becomes a natural number over a commutative
  ring of characteristic zero; `TauCeti.SymmetricFunction.schurBasis_repr_nonneg_of_map_eq_of` is
  the case of a homogeneous image.
* `TauCeti.SymmetricFunction.map_aeval`, `TauCeti.SymmetricFunction.map_esymmAlgHom`: the change
  of coefficients commutes with polynomial evaluation, in particular at the elementary symmetric
  functions.
* `TauCeti.SymmetricFunction.esymmAlgEquiv_symm_map`: over commutative rings, the change of
  coefficients commutes with the inverse of the free generation by the elementary symmetric
  functions.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 2: the ring `Λ_A = Λ_ℤ ⊗ A` of symmetric functions with coefficients in a commutative
  ring `A`, and Section 3: the Schur functions form a `ℤ`-basis of `Λ`.
-/

public section

namespace TauCeti

open MvPolynomial DirectSum

section Lift

variable {R S : Type*} [CommSemiring R] [CommSemiring S] {σ : R →+* S} {k l : ℕ}
  (φ : ∀ d : ℕ, MvPolynomial (Fin d) R →ₛₗ[σ] MvPolynomial (Fin d) S)
  (hφ : ∀ d, ∀ p ∈ symmetricHomogeneousSubmodule (Fin d) R k,
    φ d p ∈ symmetricHomogeneousSubmodule (Fin d) S l)
  (hφ' : ∀ d p, aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) S) 0) (φ (d + 1) p) =
    φ d (aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) p))

/-- **The map of symmetric functions induced by maps of polynomials**: given `σ`-semilinear maps
`φ d` of the polynomials in each finite alphabet `Fin d` that send the symmetric polynomials
homogeneous of degree `k` to symmetric polynomials homogeneous of degree `l` and commute with
setting the last variable to zero, the `σ`-semilinear map from the symmetric functions of degree
`k` to those of degree `l` applying `φ d` to the member of a compatible family in each alphabet
`Fin d`. -/
noncomputable def stableSymmetricLift :
    stableSymmetricSubmodule R k →ₛₗ[σ] stableSymmetricSubmodule S l :=
  LinearMap.codRestrict _
    { toFun x d := ⟨φ d (stableSymmetricProj R k d x), hφ d _ (Subtype.prop _)⟩
      map_add' x y := funext fun d => Subtype.ext <| by simp
      map_smul' r x := funext fun d => Subtype.ext <| by simp }
    fun x => mem_stableSymmetricSubmodule.mpr fun d => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hφ', aeval_snoc_zero_stableSymmetricProj]

/-- **The induced map of symmetric functions is computed in each finite alphabet** by `φ d`. -/
@[simp]
theorem coe_stableSymmetricProj_stableSymmetricLift (d : ℕ) (x : stableSymmetricSubmodule R k) :
    (stableSymmetricProj S l d (stableSymmetricLift φ hφ hφ' x) : MvPolynomial (Fin d) S) =
      φ d (stableSymmetricProj R k d x) := by
  rw [stableSymmetricProj_apply, stableSymmetricLift, LinearMap.codRestrict_apply,
    LinearMap.coe_mk, AddHom.coe_mk]

end Lift

section CommSemiring

variable {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
  (f : R →+* S) (g : S →+* T) {n : ℕ}

variable (n) in
/-- **Change of coefficients for the symmetric functions of degree `n`**: the `f`-semilinear map
applying `MvPolynomial.map f` to the member of a compatible family in each finite alphabet. -/
noncomputable def stableSymmetricMap :
    stableSymmetricSubmodule R n →ₛₗ[f] stableSymmetricSubmodule S n :=
  stableSymmetricLift (fun d => mapSemilinear (Fin d) f)
    (fun _ _ hp => by
      rw [mapSemilinear_apply]
      exact mem_symmetricHomogeneousSubmodule.mpr
        ⟨(mem_symmetricHomogeneousSubmodule.mp hp).1.map f,
          (mem_symmetricHomogeneousSubmodule.mp hp).2.map f⟩)
    fun _ p => by simpa only [mapSemilinear_apply] using aeval_snoc_zero_map f p

/-- **Changing coefficients is computed in each finite alphabet.** -/
@[simp]
theorem coe_stableSymmetricProj_stableSymmetricMap (d : ℕ) (x : stableSymmetricSubmodule R n) :
    (stableSymmetricProj S n d (stableSymmetricMap f n x) : MvPolynomial (Fin d) S) =
      MvPolynomial.map f (stableSymmetricProj R n d x) := by
  rw [stableSymmetricMap, coe_stableSymmetricProj_stableSymmetricLift, mapSemilinear_apply]

/-- Changing coefficients along the identity is the identity. -/
@[simp]
theorem stableSymmetricMap_id :
    stableSymmetricMap (RingHom.id R) n = LinearMap.id :=
  LinearMap.ext fun x => stableSymmetricSubmodule_ext fun d => Subtype.ext <| by
    simp [MvPolynomial.map_id]

/-- Changing coefficients along `f` and then along `g` is changing them along `g.comp f`. -/
@[simp]
theorem stableSymmetricMap_stableSymmetricMap (x : stableSymmetricSubmodule R n) :
    stableSymmetricMap g n (stableSymmetricMap f n x) = stableSymmetricMap (g.comp f) n x :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by simp [MvPolynomial.map_map]

/-- **Changing coefficients is injective when `f` is.** -/
theorem stableSymmetricMap_injective (hf : Function.Injective f) :
    Function.Injective (stableSymmetricMap f n) := fun x y h =>
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| map_injective f hf <| by
    rw [← coe_stableSymmetricProj_stableSymmetricMap, h,
      coe_stableSymmetricProj_stableSymmetricMap]

/-- **Changing coefficients fixes the Schur functions.** -/
@[simp]
theorem stableSymmetricMap_stableSchur (μ : n.Partition) :
    stableSymmetricMap f n (stableSchur R μ) = stableSchur S μ :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by simp [map_schurPoly]

/-- Changing coefficients fixes the elementary symmetric functions. -/
@[simp]
theorem stableSymmetricMap_stableEsymm :
    stableSymmetricMap f n (stableEsymm R n) = stableEsymm S n :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by simp [map_esymm]

/-- Changing coefficients fixes the complete homogeneous symmetric functions. -/
@[simp]
theorem stableSymmetricMap_stableHsymm :
    stableSymmetricMap f n (stableHsymm R n) = stableHsymm S n :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by simp [map_hsymm]

/-- Changing coefficients fixes the power sum symmetric functions. -/
@[simp]
theorem stableSymmetricMap_stablePsum (hn : n ≠ 0) :
    stableSymmetricMap f n (stablePsum R hn) = stablePsum S hn :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by simp [psum]

/-- **Changing coefficients fixes the power-sum product symmetric functions.** -/
@[simp]
theorem stableSymmetricMap_stablePsumPart (μ : n.Partition) :
    stableSymmetricMap f n (stablePsumPart R μ) = stablePsumPart S μ :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by
    simp only [coe_stableSymmetricProj_stableSymmetricMap, coe_stableSymmetricProj_stablePsumPart,
      psumPart, map_multiset_prod, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun i _ => by simp [psum])

/-- Changing coefficients fixes the unit of the symmetric functions. -/
@[simp]
theorem stableSymmetricMap_stableSymmetricOne :
    stableSymmetricMap f 0 (stableSymmetricOne R) = stableSymmetricOne S :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by simp

/-- Changing coefficients is multiplicative in the degrees. -/
@[simp]
theorem stableSymmetricMap_stableSymmetricMul {m : ℕ} (x : stableSymmetricSubmodule R n)
    (y : stableSymmetricSubmodule R m) :
    stableSymmetricMap f (n + m) (stableSymmetricMul R n m x y) =
      stableSymmetricMul S n m (stableSymmetricMap f n x) (stableSymmetricMap f m y) :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by simp

namespace SymmetricFunction

/-- The additive map underlying the change of coefficients of the symmetric functions. -/
private noncomputable def mapAux : SymmetricFunction R →+ SymmetricFunction S :=
  DirectSum.map fun n => (stableSymmetricMap f n).toAddMonoidHom

private theorem specialization_mapAux (d : ℕ) (x : SymmetricFunction R) :
    specialization S d (mapAux f x) = MvPolynomial.map f (specialization R d x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n x => simp [mapAux]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- **Change of coefficients for the symmetric functions**: the ring homomorphism `Λ_R →+* Λ_S`
applying `f` to the coefficients of the members of compatible families in all degrees. -/
noncomputable def map : SymmetricFunction R →+* SymmetricFunction S where
  __ := mapAux f
  map_one' := ext_specialization fun d => by simp [specialization_mapAux]
  map_mul' x y := ext_specialization fun d => by simp [specialization_mapAux]

/-- As a function, the change of coefficients is the direct sum of the degreewise changes of
coefficients `TauCeti.stableSymmetricMap`. -/
theorem coe_map :
    ⇑(map f) = DirectSum.map fun n => (stableSymmetricMap f n).toAddMonoidHom :=
  funext fun _ => rfl

/-- The change of coefficients acts on each degree by `TauCeti.stableSymmetricMap`. -/
@[simp]
theorem map_apply (x : SymmetricFunction R) (n : ℕ) :
    map f x n = stableSymmetricMap f n (x n) :=
  DirectSum.map_apply (fun n => (stableSymmetricMap f n).toAddMonoidHom) n x

/-- The change of coefficients of a symmetric function of degree `n`. -/
@[simp]
theorem map_of (x : stableSymmetricSubmodule R n) :
    map f (DirectSum.of _ n x) = DirectSum.of _ n (stableSymmetricMap f n x) :=
  DirectSum.map_of (fun n => (stableSymmetricMap f n).toAddMonoidHom) n x

/-- Changing coefficients fixes the power sums `TauCeti.SymmetricFunction.psumOrZero`. -/
@[simp]
theorem map_psumOrZero (n : ℕ) : map f (psumOrZero R n) = psumOrZero S n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn]

/-- **Changing coefficients commutes with specialization**: in `d` variables, the change of
coefficients of a symmetric function is the change of coefficients of the polynomial. -/
@[simp]
theorem specialization_map (d : ℕ) (x : SymmetricFunction R) :
    specialization S d (map f x) = MvPolynomial.map f (specialization R d x) :=
  specialization_mapAux f d x

/-- Changing coefficients along the identity is the identity. -/
@[simp]
theorem map_id : map (RingHom.id R) = RingHom.id (SymmetricFunction R) :=
  RingHom.ext fun x => ext_specialization fun d => by simp [MvPolynomial.map_id]

/-- Changing coefficients along `f` and then along `g` is changing them along `g.comp f`. -/
@[simp]
theorem map_map (x : SymmetricFunction R) : map g (map f x) = map (g.comp f) x :=
  ext_specialization fun d => by simp [MvPolynomial.map_map]

/-- Changing coefficients along `f` and then along `g` is changing them along `g.comp f`. -/
theorem map_comp_map : (map g).comp (map f) = map (g.comp f) :=
  RingHom.ext (map_map f g)

/-- **Changing coefficients sends a scalar to its image under `f`.** -/
@[simp]
theorem map_algebraMap (r : R) :
    map f (algebraMap R (SymmetricFunction R) r) = algebraMap S (SymmetricFunction S) (f r) :=
  ext_specialization fun d => by simp

/-- **Changing coefficients sends `r • x` to `f r • map f x`.** -/
@[simp]
protected theorem map_smul (r : R) (x : SymmetricFunction R) :
    map f (r • x) = f r • map f x := by
  rw [Algebra.smul_def, map_mul, map_algebraMap, Algebra.smul_def]

/-- **The change of coefficients is injective when `f` is.** -/
theorem map_injective (hf : Function.Injective f) : Function.Injective (map f) := by
  rw [coe_map]
  exact (DirectSum.map_injective _).2 fun _ => stableSymmetricMap_injective f hf

/-- **A symmetric function over `S` comes from `R` exactly when each of its homogeneous components
does.** -/
theorem mem_range_map_iff {y : SymmetricFunction S} :
    y ∈ Set.range (map f) ↔ ∀ n, y n ∈ Set.range (stableSymmetricMap f n) := by
  rw [coe_map, ← AddMonoidHom.coe_mrange, SetLike.mem_coe, DirectSum.mrange_map]
  simp [AddSubmonoid.mem_pi]

/-- **Changing coefficients commutes with polynomial evaluation**: it changes the coefficients of
the polynomial and the values of the variables. -/
protected theorem map_aeval {ι : Type*} (x : ι → SymmetricFunction R) (p : MvPolynomial ι R) :
    map f (aeval x p) = aeval (fun i => map f (x i)) (MvPolynomial.map f p) := by
  have h : (map f).comp (aeval x).toRingHom =
      (aeval fun i => map f (x i)).toRingHom.comp (MvPolynomial.map f) :=
    MvPolynomial.ringHom_ext (fun r => by simp [← algebraMap_eq]) (fun i => by simp)
  exact DFunLike.congr_fun h p

/-- **Changing coefficients commutes with polynomial evaluation at the elementary symmetric
functions**: it changes the coefficients of the polynomial. -/
@[simp]
theorem map_esymmAlgHom (p : MvPolynomial ℕ R) :
    map f (esymmAlgHom R p) = esymmAlgHom S (MvPolynomial.map f p) := by
  rw [aeval_unique (esymmAlgHom R), aeval_unique (esymmAlgHom S), SymmetricFunction.map_aeval]
  congr 2
  funext r
  simp

end SymmetricFunction

end CommSemiring

section CommRing

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}

/-- **Changing coefficients acts on Schur coordinates by `f`.** -/
@[simp]
theorem stableSchurBasis_repr_stableSymmetricMap (x : stableSymmetricSubmodule R n)
    (μ : n.Partition) :
    (stableSchurBasis S n).repr (stableSymmetricMap f n x) μ =
      f ((stableSchurBasis R n).repr x μ) := by
  have h : stableSymmetricMap f n (∑ μ, (stableSchurBasis R n).repr x μ • stableSchur R μ) =
      ∑ μ, f ((stableSchurBasis R n).repr x μ) • stableSchur S μ := by
    simp [map_smulₛₗ]
  simp only [← stableSchurBasis_apply, Module.Basis.sum_repr] at h
  rw [h, Module.Basis.repr_sum_self]

/-- **A Schur expansion descends along an injective change of coefficients**: let `x` be a symmetric
function of degree `n` over a commutative semiring `A`, and `f : A →+* S` an injective homomorphism
to a commutative ring. If the image of `x` over `S` has Schur coordinates `f c_μ` with `c_μ` in `A`,
then for every homomorphism `g : A →+* B` of commutative semirings the image of `x` over `B` is
`∑_μ g(c_μ) s_μ`. For `A = ℕ` and `S = ℤ`, a Schur expansion with natural coefficients proved over
`ℤ` holds over every commutative semiring. -/
theorem stableSymmetricMap_eq_sum_smul_stableSchur_of_repr {A B : Type*} [CommSemiring A]
    [CommSemiring B] {f : A →+* S} (hf : Function.Injective f) (g : A →+* B)
    {x : stableSymmetricSubmodule A n} {c : n.Partition → A}
    (h : ∀ μ, (stableSchurBasis S n).repr (stableSymmetricMap f n x) μ = f (c μ)) :
    stableSymmetricMap g n x = ∑ μ, g (c μ) • stableSchur B μ := by
  have hx : x = ∑ μ, c μ • stableSchur A μ :=
    stableSymmetricMap_injective f hf <|
      (stableSchurBasis S n).ext_elem fun μ => by simp [h, map_smulₛₗ, Finsupp.single_apply]
  simp [hx, map_smulₛₗ]

/-- **A symmetric function of degree `n` over `S` comes from `R` exactly when its Schur coordinates
lie in the range of `f`.** For the inclusion `ℤ → ℂ`, the integral symmetric functions of degree `n`
are the lattice of integral Schur coordinates. -/
theorem mem_range_stableSymmetricMap_iff {y : stableSymmetricSubmodule S n} :
    y ∈ Set.range (stableSymmetricMap f n) ↔
      ∀ μ, (stableSchurBasis S n).repr y μ ∈ f.range := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨x, rfl⟩ μ
    simp
  · choose c hc using h
    refine ⟨∑ μ, c μ • stableSchur R μ, ?_⟩
    conv_rhs => rw [← (stableSchurBasis S n).sum_repr y]
    simp [hc]

/-- **Changing coefficients is surjective when `f` is.** -/
theorem stableSymmetricMap_surjective (hf : Function.Surjective f) :
    Function.Surjective (stableSymmetricMap f n) := fun _ =>
  (mem_range_stableSymmetricMap_iff f).2 fun _ => hf _

namespace SymmetricFunction

/-- **The change of coefficients is surjective when `f` is.** -/
theorem map_surjective (hf : Function.Surjective f) : Function.Surjective (map f) := by
  rw [coe_map]
  exact (DirectSum.map_surjective _).2 fun _ => stableSymmetricMap_surjective f hf

/-- **Changing coefficients acts on Schur coordinates by `f`**, in all degrees at once. Not a `simp`
lemma: `simp` proves it from `TauCeti.SymmetricFunction.schurBasis_repr_apply` and
`TauCeti.stableSchurBasis_repr_stableSymmetricMap`. -/
theorem schurBasis_repr_map (x : SymmetricFunction R) (κ : Σ n : ℕ, n.Partition) :
    (schurBasis S).repr (map f x) κ = f ((schurBasis R).repr x κ) := by
  simp

/-- **Schur positivity over `ℤ` can be checked after a change of coefficients**: if a Schur
coordinate of the image of a symmetric function `F` with integer coefficients over a commutative
ring `S` of characteristic zero is a natural number, then that Schur coordinate of `F` is
nonnegative. -/
theorem schurBasis_repr_nonneg_of_repr_map_eq_natCast [CharZero S] {F : SymmetricFunction ℤ}
    {κ : Σ n : ℕ, n.Partition} {m : ℕ}
    (h : (schurBasis S).repr (map (Int.castRingHom S) F) κ = m) :
    0 ≤ (schurBasis ℤ).repr F κ := by
  rw [schurBasis_repr_map, eq_intCast] at h
  have h' : (schurBasis ℤ).repr F κ = m := by exact_mod_cast h
  exact h' ▸ Int.natCast_nonneg m

/-- **Schur positivity over `ℤ` of a homogeneous symmetric function**, checked after a change of
coefficients: if the image of a symmetric function `F` with integer coefficients over a commutative
ring `S` of characteristic zero is homogeneous and its Schur coordinates are natural numbers, then
the Schur coordinates of `F` are nonnegative. -/
theorem schurBasis_repr_nonneg_of_map_eq_of [CharZero S] {F : SymmetricFunction ℤ}
    {y : stableSymmetricSubmodule S n} (hF : map (Int.castRingHom S) F = DirectSum.of _ n y)
    (hy : ∀ μ, ∃ m : ℕ, (stableSchurBasis S n).repr y μ = m) (κ : Σ n : ℕ, n.Partition) :
    0 ≤ (schurBasis ℤ).repr F κ := by
  obtain ⟨k, μ⟩ := κ
  obtain rfl | hk := eq_or_ne n k
  · obtain ⟨m, hm⟩ := hy μ
    exact schurBasis_repr_nonneg_of_repr_map_eq_natCast (S := S) (m := m) (by
      rw [hF, schurBasis_repr_apply, DirectSum.of_eq_same, hm])
  · exact schurBasis_repr_nonneg_of_repr_map_eq_natCast (S := S) (m := 0) (by
      simp [hF, DirectSum.of_eq_of_ne _ _ _ hk.symm])

/-- **Changing coefficients commutes with the inverse of the free generation by the elementary
symmetric functions**: the polynomial in the `e_r` representing the image of `x` is the image of the
polynomial representing `x`. -/
@[simp]
theorem esymmAlgEquiv_symm_map (x : SymmetricFunction R) :
    (esymmAlgEquiv S).symm (map f x) = MvPolynomial.map f ((esymmAlgEquiv R).symm x) := by
  rw [AlgEquiv.symm_apply_eq, esymmAlgEquiv_apply, ← map_esymmAlgHom, ← esymmAlgEquiv_apply,
    AlgEquiv.apply_symm_apply]

end SymmetricFunction

end CommRing

end TauCeti
