/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.NovikovSeries.Field
public import TauCeti.RingTheory.NovikovSeries.Functoriality
import TauCeti.Algebra.Group.Prod
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic
import TauCeti.RingTheory.Ideal.MinimalPrime.Finite

/-!
# Novikov series over a period kernel and their field components

Let `N : H →+ ℝ` be a period homomorphism and `e : H ≃+ F × T` a splitting of the exponent group
whose second factor lies in the period kernel, `N (e⁻¹ (0, t)) = 0`. The period of an exponent
then only depends on its `F`-component, through the period map `splitPeriod N e` of `F`. All the
exponents of a coset `e⁻¹ ({x} × T)` have the same period, so a Novikov series has only finitely
many nonzero coefficients there, and these form an element of the group ring `R[T]`. Hence a
Novikov series on `H` is a Novikov series on `F` with coefficients in `R[T]`
(`TauCeti.NovikovSeries.splitRingEquiv`):

`Nov(R, H, N) ≃+* Nov(R[T], F, N|F)`,  `((Φ a).coeff x).coeff t = a.coeff (e⁻¹ (x, t))`,

for `Φ = splitRingEquiv e hN` (`TauCeti.NovikovSeries.coeff_coeff_splitRingEquiv`).

No finiteness of `T` is assumed, and no order or injectivity of the period map on `F`. When `F` is
ordered by an injective period, the same coefficients read as locally finite Hahn series over
`R[T]` (`TauCeti.NovikovSeries.hahnSeriesEquiv`); here the target is again a Novikov ring, so that
`TauCeti.NovikovSeries.isField_iff` and changes of coefficients apply to it. When `H` is finitely
generated, the period kernel `ker N` has such a complement `F`, since `H ⧸ ker N` embeds into `ℝ`
and is therefore free, and `N` is injective on `F`; then the right side has coefficients in the
group ring of the whole period kernel.

The second part of the file reads Novikov series over a coefficient ring `A`, such as `R[T]`, in
the fraction fields of its irreducible components. For each minimal prime `𝔭` of `A`, reducing the
coefficients modulo `𝔭` and including `A ⧸ 𝔭` in its fraction field gives a ring homomorphism
`Nov(A, F, N) → Nov(Frac(A ⧸ 𝔭), F, N)`. Together they form the reduction
`TauCeti.NovikovSeries.minimalPrimeReduction`, into the product over the minimal primes. When `N` is
injective, each factor is a field (`TauCeti.NovikovSeries.isField_fractionRing_quotient`), by
`TauCeti.NovikovSeries.isField_iff`. When `A` is reduced, the reduction is injective
(`TauCeti.NovikovSeries.minimalPrimeReduction_injective`), since the minimal primes of a reduced
ring meet in `0`. When moreover `A` has finitely many minimal primes, no component of the reduction
of a non-zero-divisor vanishes
(`TauCeti.NovikovSeries.minimalPrimeReduction_apply_ne_zero_of_mem_nonZeroDivisors`): if the
coefficients of a series all lie in a minimal prime `𝔭`, a single element `s ∉ 𝔭` of `A` kills them
all, so `s` kills the series. For injective `N` the reduction therefore sends non-zero-divisors to
units (`TauCeti.NovikovSeries.isUnit_minimalPrimeReduction`), so the reduction extends to any total
ring of fractions of `Nov(A, F, N)` (`TauCeti.NovikovSeries.fractionReduction`), and this extension
is injective (`TauCeti.NovikovSeries.fractionReduction_injective`).

Combined with the splitting, when `R[T]` is reduced with finitely many minimal primes and `N` is
injective on `F`, the reduction extends to any total ring of fractions of `Nov(R, H, N)`
(`TauCeti.NovikovSeries.splitFractionReduction`), and this extension is injective
(`TauCeti.NovikovSeries.splitFractionReduction_injective`): the total ring of fractions of
`Nov(R, H, N)` embeds into the finite product, over the minimal primes `𝔭` of `R[T]`, of the
Novikov fields `Nov(Frac(R[T] ⧸ 𝔭), F, N|F)`. For a finitely generated `H`, with `T` the period
kernel and `R = ℤ`, these are Novikov rings over the characteristic-zero fields of the
components of the kernel group algebra, on an exponent group with injective period map. The
torsion of a based complex over `Nov(ℤ, H, N)` takes its values in this total ring of fractions,
and the embedding reads it in Novikov fields, where every nonzero element has a least period.

The splitting preserves the period filtrations
(`TauCeti.NovikovSeries.splitRingEquiv_mem_periodFiltration`), and both the splitting and the
reduction are continuous for the period topologies
(`TauCeti.NovikovSeries.continuous_splitRingEquiv`,
`TauCeti.NovikovSeries.continuous_minimalPrimeReduction`), so on series the embedding into the
product of Novikov fields is continuous
(`TauCeti.NovikovSeries.continuous_splitFractionReduction_comp_algebraMap`). This is how high-period
changes of a series, and of the matrices of a based complex, are read in the Novikov fields.

## Main definitions

* `TauCeti.NovikovSeries.splitPeriod N e`: the period map of the first factor of `e : H ≃+ F × T`.
* `TauCeti.NovikovSeries.splitRingEquiv e hN`: `Nov(R, H, N) ≃+* Nov(R[T], F, splitPeriod N e)`.
* `TauCeti.NovikovSeries.minimalPrimeReduction A N`: the reduction of the coefficients modulo the
  minimal primes of `A`, into the Novikov rings over the fraction fields of the quotients.
* `TauCeti.NovikovSeries.fractionReduction`: its extension to a total ring of fractions of
  `Nov(A, F, N)`.
* `TauCeti.NovikovSeries.splitFractionReduction`: the extension of the reduction after the
  splitting to a total ring of fractions of `Nov(R, H, N)`.

## Main results

* `TauCeti.NovikovSeries.coeff_coeff_splitRingEquiv`,
  `TauCeti.NovikovSeries.coeff_splitRingEquiv_symm`: the coefficients of the splitting.
* `TauCeti.NovikovSeries.isField_fractionRing_quotient`: the factors are fields when `N` is
  injective.
* `TauCeti.NovikovSeries.minimalPrimeReduction_injective`: the reduction is injective over a
  reduced ring.
* `TauCeti.NovikovSeries.minimalPrimeReduction_apply_ne_zero_of_mem_nonZeroDivisors`,
  `TauCeti.NovikovSeries.isUnit_minimalPrimeReduction`: no component of the reduction of a
  non-zero-divisor vanishes, so it is a unit when `N` is injective.
* `TauCeti.NovikovSeries.fractionReduction_injective`: when `A` is reduced with finitely many
  minimal primes and `N` is injective, the total ring of fractions of `Nov(A, F, N)` embeds into a
  finite product of Novikov fields.
* `TauCeti.NovikovSeries.splitFractionReduction_injective`: when `R[T]` is reduced with finitely
  many minimal primes and `N` is injective on `F`, the total ring of fractions embeds into a finite
  product of Novikov fields.
* `TauCeti.NovikovSeries.continuous_splitRingEquiv`,
  `TauCeti.NovikovSeries.continuous_minimalPrimeReduction`,
  `TauCeti.NovikovSeries.continuous_splitFractionReduction_comp_algebraMap`: the splitting, the
  reduction and, on series, the embedding into the product of Novikov fields are continuous for the
  period topologies.

## References

* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  §2.1 (the field components of the total ring of fractions of a Novikov ring and their
  embeddings into Novikov rings over fields).
-/

public section

noncomputable section

open Function

namespace TauCeti

namespace NovikovSeries

/-! ### Splitting off a subgroup of the period kernel -/

section Splitting

variable {R H F T : Type*} [CommSemiring R] [AddCommGroup H] [AddCommGroup F] [AddCommGroup T]
  {N : H →+ ℝ} (e : H ≃+ F × T)

/-- The period map of the first factor of a splitting `e : H ≃+ F × T`: the period of
`e⁻¹ (x, 0)`. -/
def splitPeriod (N : H →+ ℝ) (e : H ≃+ F × T) : F →+ ℝ :=
  N.comp (e.symm.toAddMonoidHom.comp (AddMonoidHom.inl F T))

@[simp]
theorem splitPeriod_apply (x : F) : splitPeriod N e x = N (e.symm (x, 0)) :=
  (rfl)

variable {e}

/-- If the second factor of `e : H ≃+ F × T` lies in the period kernel, the period of an exponent
is the period of its first component. -/
theorem apply_eq_splitPeriod (hN : ∀ t, N (e.symm (0, t)) = 0) (h : H) :
    N h = splitPeriod N e (e h).1 :=
  (N.apply_eq_apply_symm_fst_of_forall e hN h).trans (splitPeriod_apply e _).symm

/-- The first component of `e` rescales periods by `1`, so it maps Novikov series on `H` to
Novikov series on `F` for the period map `splitPeriod N e`. -/
private theorem exists_splitPeriod_rescale (hN : ∀ t, N (e.symm (0, t)) = 0) :
    ∃ c > 0, ∀ h, splitPeriod N e (((AddMonoidHom.fst F T).comp e.toAddMonoidHom) h) = c * N h :=
  ⟨1, one_pos, fun h => by simp [apply_eq_splitPeriod hN h]⟩

variable (R e)

/-- The character `h ↦ e^t` of `H` with values in `R[T]`, for the `T`-component `t` of `e h`. -/
private def splitCharacter : Multiplicative H →* AddMonoidAlgebra R T :=
  (AddMonoidAlgebra.of R T).comp
    (AddMonoidHom.toMultiplicative ((AddMonoidHom.snd F T).comp e.toAddMonoidHom))

variable {R}

/-- A Novikov series on `H` as a Novikov series on `F` with coefficients in `R[T]`, as a ring
homomorphism: include the coefficients in `R[T]`, multiply the coefficient at `h` by `e^t` for the
`T`-component `t` of `e h`, and collect each coset `e⁻¹ ({x} × T)` at `x`. -/
private def splitRingHom (hN : ∀ t, N (e.symm (0, t)) = 0) :
    NovikovSeries R H N →+* NovikovSeries (AddMonoidAlgebra R T) F (splitPeriod N e) :=
  (mapRingHom (RingHom.id _) ((AddMonoidHom.fst F T).comp e.toAddMonoidHom)
      (exists_splitPeriod_rescale hN)).comp
    ((twist (splitCharacter R e)).comp
      (mapRingHom (algebraMap R (AddMonoidAlgebra R T)) (AddMonoidHom.id H)
        exists_period_rescale_id))

/-- The coefficient at `(x, t)` of the split series is the coefficient at `e⁻¹ (x, t)`. -/
private theorem coeff_coeff_splitRingHom (hN : ∀ t, N (e.symm (0, t)) = 0)
    (a : NovikovSeries R H N) (x : F) (t : T) :
    ((splitRingHom e hN a).coeff x).coeff t = a.coeff (e.symm (x, t)) := by
  classical
  -- The exponents of nonzero coefficient over `x` form a finite set `s`.
  set φ := (AddMonoidHom.fst F T).comp e.toAddMonoidHom
  have hφ : ∃ c > 0, ∀ h, splitPeriod N e (φ h) = c * N h := exists_splitPeriod_rescale hN
  set s := (a.finite_support_inter_preimage_singleton hφ x).toFinset
  have hs : ∀ h ∈ s, a.coeff h ≠ 0 ∧ (e h).1 = x := fun h hh => by
    simpa [s, φ, mem_support] using hh
  rw [splitRingHom, RingHom.comp_apply, mapRingHom_apply, coeff_map_eq_sum _ _ _ _ s
      (fun h hh => by
        refine (Set.Finite.mem_toFinset _).2 ⟨mem_support.2 fun ha => mem_support.1 hh.1 ?_, hh.2⟩
        simp [ha])
      fun h hh => (hs h hh).2]
  refine (?_ : _ = ∑ h ∈ s, if (e h).2 = t then a.coeff h else 0).trans ?_
  · simp [splitCharacter, coeff_map_id_right, AddMonoidAlgebra.coe_algebraMap,
      AddMonoidAlgebra.coeff_sum, sum_apply, Finsupp.single_apply]
    exact Finset.sum_congr rfl fun _ _ => if_congr eq_comm rfl rfl
  -- Only the exponent `e⁻¹ (x, t)` contributes, if it lies in `s`.
  have hcond : ∀ h ∈ s, ((e h).2 = t ↔ e.symm (x, t) = h) := fun h hh => by
    constructor
    · rintro rfl
      rw [← (hs h hh).2, Prod.mk.eta, AddEquiv.symm_apply_apply]
    · rintro rfl
      simp
  rw [Finset.sum_congr rfl fun h hh => if_congr (hcond h hh) rfl rfl, Finset.sum_ite_eq]
  split_ifs with hmem
  · rfl
  · by_contra hne
    exact hmem ((Set.Finite.mem_toFinset _).2 ⟨mem_support.2 (Ne.symm hne), by simp [φ]⟩)

/-- The coefficient function `h ↦ (b.coeff (e h).1).coeff (e h).2` of a Novikov series `b` on `F`
with coefficients in `R[T]`, as a Novikov series on `H`. -/
private def splitInv (hN : ∀ t, N (e.symm (0, t)) = 0)
    (b : NovikovSeries (AddMonoidAlgebra R T) F (splitPeriod N e)) : NovikovSeries R H N where
  coeff h := (b.coeff (e h).1).coeff (e h).2
  finite_lt C := by
    refine ((b.finite_lt C).biUnion fun x _ =>
      ((b.coeff x).coeff.support.finite_toSet.image fun t => e.symm (x, t))).subset ?_
    rintro h ⟨hh, hC⟩
    refine Set.mem_iUnion₂.2 ⟨(e h).1, ⟨fun h0 => hh (by simp [h0]), ?_⟩, (e h).2,
      Finsupp.mem_support_iff.2 hh, by simp⟩
    rwa [← apply_eq_splitPeriod hN]

/-- **Novikov series over a subgroup of the period kernel**: for a splitting `e : H ≃+ F × T` whose
second factor lies in the period kernel, a Novikov series on `H` is a Novikov series on `F` with
coefficients in the group ring `R[T]`. The coefficient at `x` of the image of `a` collects the
coefficients of `a` on the coset `e⁻¹ ({x} × T)` (`coeff_coeff_splitRingEquiv`). -/
def splitRingEquiv (hN : ∀ t, N (e.symm (0, t)) = 0) :
    NovikovSeries R H N ≃+* NovikovSeries (AddMonoidAlgebra R T) F (splitPeriod N e) :=
  { splitRingHom e hN with
    invFun := splitInv e hN
    left_inv a := ext fun h => by
      simp [splitInv, coeff_coeff_splitRingHom]
    right_inv b := ext fun x => AddMonoidAlgebra.ext <| Finsupp.ext fun t => by
      simp [splitInv, coeff_coeff_splitRingHom] }

variable (hN : ∀ t, N (e.symm (0, t)) = 0)

/-- The coefficient at `(x, t)` of the image of `a` under `splitRingEquiv` is the coefficient of
`a` at `e⁻¹ (x, t)`. -/
@[simp]
theorem coeff_coeff_splitRingEquiv (a : NovikovSeries R H N) (x : F) (t : T) :
    ((splitRingEquiv e hN a).coeff x).coeff t = a.coeff (e.symm (x, t)) :=
  coeff_coeff_splitRingHom e hN a x t

/-- The coefficient at `h` of the preimage of `b` under `splitRingEquiv` is the coefficient of `b`
at the components of `e h`. -/
@[simp]
theorem coeff_splitRingEquiv_symm (b : NovikovSeries (AddMonoidAlgebra R T) F (splitPeriod N e))
    (h : H) : ((splitRingEquiv e hN).symm b).coeff h = (b.coeff (e h).1).coeff (e h).2 := by
  obtain ⟨a, rfl⟩ := (splitRingEquiv e hN).surjective b
  simp

/-- `splitRingEquiv` sends the monomial `r e^g` to the monomial `(r e^t) e^x`, where
`e g = (x, t)`. -/
@[simp]
theorem splitRingEquiv_single (g : H) (r : R) :
    splitRingEquiv e hN (single g r) = single (e g).1 (AddMonoidAlgebra.single (e g).2 r) := by
  classical
  refine ext fun x => AddMonoidAlgebra.ext <| Finsupp.ext fun t => ?_
  rw [coeff_coeff_splitRingEquiv, coeff_single, coeff_single]
  by_cases hx : (e g).1 = x
  · subst hx
    by_cases ht : (e g).2 = t
    · subst ht
      simp
    · have : g ≠ e.symm ((e g).1, t) := fun h => ht (by rw [h]; simp)
      simp [Ne.symm this, AddMonoidAlgebra.coeff_single, ht]
  · have : g ≠ e.symm (x, t) := fun h => hx (by rw [h]; simp)
    simp [Ne.symm this, Ne.symm hx]

end Splitting

/-! ### Reduction modulo the minimal primes of the coefficients -/

section MinimalPrimes

variable (A : Type*) {F : Type*} [CommRing A] [AddCommGroup F] (N : F →+ ℝ)

/-- The reduction of the coefficients of Novikov series over `A` modulo the minimal primes `𝔭` of
`A`, followed by the inclusion of `A ⧸ 𝔭` into its fraction field: a ring homomorphism into the
product over the minimal primes of the Novikov rings over these fraction fields. -/
def minimalPrimeReduction :
    NovikovSeries A F N →+* ∀ 𝔭 : minimalPrimes A, NovikovSeries (FractionRing (A ⧸ 𝔭.val)) F N :=
  RingHom.pi fun 𝔭 => mapRingHom ((algebraMap (A ⧸ 𝔭.val) (FractionRing (A ⧸ 𝔭.val))).comp
    (Ideal.Quotient.mk 𝔭.val)) (AddMonoidHom.id F) exists_period_rescale_id

variable {A N}

/-- The coefficients of the component at `𝔭` of the reduction are the images of the coefficients
in the fraction field of `A ⧸ 𝔭`. -/
@[simp]
theorem coeff_minimalPrimeReduction (a : NovikovSeries A F N) (𝔭 : minimalPrimes A) (x : F) :
    (minimalPrimeReduction A N a 𝔭).coeff x =
      algebraMap (A ⧸ 𝔭.val) (FractionRing (A ⧸ 𝔭.val)) (Ideal.Quotient.mk 𝔭.val (a.coeff x)) := by
  simp [minimalPrimeReduction, mapRingHom_apply]

/-- The component at `𝔭` of the reduction of `a` vanishes exactly when every coefficient of `a`
lies in `𝔭`. -/
theorem minimalPrimeReduction_apply_eq_zero_iff (a : NovikovSeries A F N) (𝔭 : minimalPrimes A) :
    minimalPrimeReduction A N a 𝔭 = 0 ↔ ∀ x, a.coeff x ∈ 𝔭.val := by
  simp [NovikovSeries.ext_iff, Ideal.Quotient.eq_zero_iff_mem]

/-- **The components of the reduction are fields** when the period map is injective: the
coefficients form the fraction field of the domain `A ⧸ 𝔭`. -/
theorem isField_fractionRing_quotient (hN : Injective N) (𝔭 : minimalPrimes A) :
    IsField (NovikovSeries (FractionRing (A ⧸ 𝔭.val)) F N) :=
  have : 𝔭.val.IsPrime := 𝔭.property.1.1
  isField_iff.2 ⟨Field.toIsField _, hN⟩

/-- **The reduction modulo the minimal primes is injective over a reduced ring**: a series all of
whose coefficients lie in every minimal prime has coefficients in the nilradical, which is `0`. -/
theorem minimalPrimeReduction_injective [IsReduced A] :
    Injective (minimalPrimeReduction A N) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ext fun x => ?_
  refine Ideal.injective_pi_quotient_mk_minimalPrimes A (funext fun 𝔭 => ?_)
  simp only [RingHom.pi_apply]
  exact Ideal.Quotient.eq_zero_iff_mem.2
    ((minimalPrimeReduction_apply_eq_zero_iff a 𝔭).1 (congr_fun ha 𝔭) x)

/-- **No component of the reduction of a non-zero-divisor vanishes**, over a reduced ring with
finitely many minimal primes: if all the coefficients of `a` lay in the minimal prime `𝔭`, a single
element `s ∉ 𝔭` killing `𝔭` would kill `a`. -/
theorem minimalPrimeReduction_apply_ne_zero_of_mem_nonZeroDivisors [IsReduced A]
    (hfin : (minimalPrimes A).Finite) {a : NovikovSeries A F N}
    (ha : a ∈ nonZeroDivisors (NovikovSeries A F N)) (𝔭 : minimalPrimes A) :
    minimalPrimeReduction A N a 𝔭 ≠ 0 := by
  intro h0
  obtain ⟨s, hs𝔭, hs⟩ :=
    Ideal.exists_notMem_forall_mul_eq_zero_of_mem_minimalPrimes hfin 𝔭.property
  have hcoeff := (minimalPrimeReduction_apply_eq_zero_iff a 𝔭).1 h0
  have hsa : single 0 s * a = 0 := ext fun x => by
    rw [coeff_single_zero_mul, hs _ (hcoeff x), coeff_zero]
  rw [mul_right_mem_nonZeroDivisors_eq_zero_iff ha, single_eq_zero_iff] at hsa
  exact hs𝔭 (hsa ▸ 𝔭.val.zero_mem)

/-- **Non-zero-divisors reduce to units.** Over a reduced ring with finitely many minimal primes,
for an injective period map, the reduction of a non-zero-divisor modulo the minimal primes is a
unit of the product of Novikov fields. -/
theorem isUnit_minimalPrimeReduction [IsReduced A] (hfin : (minimalPrimes A).Finite)
    (hN : Injective N) {a : NovikovSeries A F N} (ha : a ∈ nonZeroDivisors (NovikovSeries A F N)) :
    IsUnit (minimalPrimeReduction A N a) :=
  Pi.isUnit_iff.2 fun 𝔭 =>
    let := (isField_fractionRing_quotient hN 𝔭).toField
    isUnit_iff_ne_zero.2 (minimalPrimeReduction_apply_ne_zero_of_mem_nonZeroDivisors hfin ha 𝔭)

end MinimalPrimes

/-! ### The total ring of fractions -/

section Fraction

variable {A F : Type*} [CommRing A] [AddCommGroup F] {N : F →+ ℝ} [IsReduced A]
  (hfin : (minimalPrimes A).Finite) (hN : Injective N)
  (Q : Type*) [CommRing Q] [Algebra (NovikovSeries A F N) Q]
  [IsFractionRing (NovikovSeries A F N) Q]

/-- The extension of the reduction modulo the minimal primes to a total ring of fractions `Q` of
`Nov(A, F, N)`, for a reduced ring `A` with finitely many minimal primes and an injective period
map. Its target is a finite product of Novikov fields
(`TauCeti.NovikovSeries.isField_fractionRing_quotient`). -/
def fractionReduction :
    Q →+* ∀ 𝔭 : minimalPrimes A, NovikovSeries (FractionRing (A ⧸ 𝔭.val)) F N :=
  IsLocalization.lift (M := nonZeroDivisors (NovikovSeries A F N))
    (g := minimalPrimeReduction A N) fun a => isUnit_minimalPrimeReduction hfin hN a.property

/-- On series, the extension is the reduction modulo the minimal primes. -/
@[simp]
theorem fractionReduction_algebraMap (a : NovikovSeries A F N) :
    fractionReduction hfin hN Q (algebraMap _ Q a) = minimalPrimeReduction A N a :=
  IsLocalization.lift_eq _ a

/-- **The total ring of fractions of a Novikov ring embeds into a finite product of Novikov
fields** over the fraction fields of the components of `A`, for a reduced ring `A` with finitely
many minimal primes and an injective period map. -/
theorem fractionReduction_injective : Injective (fractionReduction hfin hN Q) := by
  rw [fractionReduction, IsLocalization.lift_injective_iff]
  intro a b
  rw [(IsFractionRing.injective _ Q).eq_iff]
  exact minimalPrimeReduction_injective.eq_iff.symm

end Fraction

/-! ### The total ring of fractions after splitting off the period kernel -/

section SplitFraction

variable {R H F T : Type*} [CommRing R] [AddCommGroup H] [AddCommGroup F] [AddCommGroup T]
  {N : H →+ ℝ} {e : H ≃+ F × T} (hN : ∀ t, N (e.symm (0, t)) = 0)
  [IsReduced (AddMonoidAlgebra R T)] (hfin : (minimalPrimes (AddMonoidAlgebra R T)).Finite)
  (hinj : Injective (splitPeriod N e))
  (Q : Type*) [CommRing Q] [Algebra (NovikovSeries R H N) Q]
  [IsFractionRing (NovikovSeries R H N) Q]

/-- The extension to a total ring of fractions `Q` of `Nov(R, H, N)` of the splitting
`Nov(R, H, N) ≃+* Nov(R[T], F, N|F)` followed by the reduction modulo the minimal primes of
`R[T]`, for a reduced group ring `R[T]` with finitely many minimal primes and an injective period
map on `F`: the splitting extended to the total rings of fractions, followed by
`TauCeti.NovikovSeries.fractionReduction`. Its target is a finite product of Novikov fields
(`TauCeti.NovikovSeries.isField_fractionRing_quotient`). -/
def splitFractionReduction :
    Q →+* ∀ 𝔭 : minimalPrimes (AddMonoidAlgebra R T),
      NovikovSeries (FractionRing (AddMonoidAlgebra R T ⧸ 𝔭.val)) F (splitPeriod N e) :=
  (fractionReduction hfin hinj
      (FractionRing (NovikovSeries (AddMonoidAlgebra R T) F (splitPeriod N e)))).comp
    (IsFractionRing.ringEquivOfRingEquiv (K := Q)
      (L := FractionRing (NovikovSeries (AddMonoidAlgebra R T) F (splitPeriod N e)))
      (splitRingEquiv (R := R) e hN)).toRingHom

/-- On series, the extension is the splitting followed by the reduction modulo the minimal
primes. -/
@[simp]
theorem splitFractionReduction_algebraMap (a : NovikovSeries R H N) :
    splitFractionReduction hN hfin hinj Q (algebraMap _ Q a) =
      minimalPrimeReduction _ _ (splitRingEquiv e hN a) := by
  simp [splitFractionReduction]

/-- **The total ring of fractions of a Novikov ring embeds into a finite product of Novikov
fields** over the fraction fields of the components of `R[T]`, on an exponent group with injective
period map. -/
theorem splitFractionReduction_injective : Injective (splitFractionReduction hN hfin hinj Q) :=
  (fractionReduction_injective hfin hinj _).comp (RingEquiv.injective _)

end SplitFraction

/-! ### Continuity for the period topologies -/

section Continuity

variable {R H F T : Type*} [CommRing R] [AddCommGroup H] [AddCommGroup F] [AddCommGroup T]
  {N : H →+ ℝ} {e : H ≃+ F × T} (hN : ∀ t, N (e.symm (0, t)) = 0)

/-- **The splitting preserves the period filtration**: a series on `H` vanishing below the period
`C` becomes a series on `F` vanishing below `C`, since `e⁻¹ (x, t)` has the period of `x`. -/
theorem splitRingEquiv_mem_periodFiltration {C : ℝ} {a : NovikovSeries R H N}
    (ha : a ∈ periodFiltration R N C) :
    splitRingEquiv e hN a ∈ periodFiltration (AddMonoidAlgebra R T) (splitPeriod N e) C :=
  mem_periodFiltration.2 fun x hx => AddMonoidAlgebra.ext <| Finsupp.ext fun t => by
    have h := mem_periodFiltration.1 ha (e.symm (x, t))
      (by rwa [apply_eq_splitPeriod hN, AddEquiv.apply_symm_apply])
    simpa using h

/-- The splitting `Nov(R, H, N) ≃+* Nov(R[T], F, N|F)` is continuous for the period topologies. -/
@[fun_prop]
theorem continuous_splitRingEquiv : Continuous (splitRingEquiv (R := R) e hN) := by
  refine continuous_of_continuousAt_zero (splitRingEquiv e hN) ?_
  rw [ContinuousAt, map_zero]
  exact (hasBasis_nhds_zero.tendsto_iff hasBasis_nhds_zero).2 fun C _ =>
    ⟨C, trivial, fun a ha => splitRingEquiv_mem_periodFiltration hN ha⟩

variable (A : Type*) [CommRing A] (N' : F →+ ℝ) in
/-- The reduction modulo the minimal primes of the coefficients is continuous for the period
topologies, with the product topology on its target. -/
@[fun_prop]
theorem continuous_minimalPrimeReduction : Continuous (minimalPrimeReduction A N') :=
  continuous_pi fun _ => continuous_mapRingHom _ _ _

variable [IsReduced (AddMonoidAlgebra R T)] (hfin : (minimalPrimes (AddMonoidAlgebra R T)).Finite)
  (hinj : Injective (splitPeriod N e))
  (Q : Type*) [CommRing Q] [Algebra (NovikovSeries R H N) Q]
  [IsFractionRing (NovikovSeries R H N) Q]

/-- On series, the extension of the splitting and the reduction to the total ring of fractions is
continuous for the period topologies: it is the splitting followed by the reduction. -/
theorem continuous_splitFractionReduction_comp_algebraMap :
    Continuous
      ((splitFractionReduction hN hfin hinj Q).comp (algebraMap (NovikovSeries R H N) Q)) := by
  have h : ⇑((splitFractionReduction hN hfin hinj Q).comp
      (algebraMap (NovikovSeries R H N) Q)) =
      minimalPrimeReduction _ _ ∘ splitRingEquiv e hN := by
    ext1 a
    simp
  rw [h]
  exact (continuous_minimalPrimeReduction _ _).comp (continuous_splitRingEquiv hN)

end Continuity

end NovikovSeries

end TauCeti
