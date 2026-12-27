/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsAdjoinRoot
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.AdjoinRoot
import TauCeti.RingTheory.PowerSeries.Coordinate.Basic

/-!
# The universal Taylor product and its weighted filtration

For a commutative ring `R` and an order `m ≥ 1`, let `A_m(R) = R[q]/(Φ_m)` be the universal
cyclotomic algebra of order `m`; its universal root `z_m` is the class of `q`. Writing `u` for the
power-series variable, the universal Taylor product is

`TaylorProduct R = ∏_{m ≥ 1} A_m(R)⟦u⟧`.

It keeps the whole algebra `A_m(R)` in each order rather than one embedded root of unity, so every
cyclotomic component survives a change of coefficients: `A_4(ℚ(i))` still has rank two over
`ℚ(i)`, and evaluating at `i` kills its nonzero class `q - i`.

Since `Φ_m` is monic of degree `φ(m)`, every element of `A_m(R)` has a unique representative of
degree less than `φ(m)`. The reduced coordinate `TauCeti.TaylorProduct.coord m k j x` is the
coefficient of `q ^ j` in the reduced representative of the coefficient of `u ^ k` in the order-`m`
component of `x`, read off with Mathlib's `IsAdjoinRootMonic.coeff`. Indexing the coefficients
from one instead, as `C_{m,l}` and `γ_{m,l,j}` with `l = k + 1`, the coefficient of `u ^ k` in
order `m` has weight `m l = m (k + 1)`.

The weighted Taylor filtration `P_{R,N} = TauCeti.TaylorProduct.weightIdeal R N` consists of the
collections whose coefficients of weight less than `N` vanish; equivalently, the order-`m`
component is divisible by `u ^ ⌊(N - 1) / m⌋`. The jet coordinate vector at precision `N` lists
the reduced coordinates of weight less than `N`; it is surjective, and its kernel is exactly
`P_{R,N}`.

The product is the inverse limit of its finite Taylor quotients `TaylorProduct R ⧸ P_{R,N}`: two
collections have the same class modulo `P_{R,N}` exactly when their coefficients of weight less
than `N` agree, so the coefficient of weight `m (k + 1)` is retained from precision
`m (k + 1) + 1` on. The filtration is therefore complete and separated: in a sequence whose
consecutive terms agree modulo deeper and deeper `P_{R,N}`, each coefficient is eventually
constant, and these eventual coefficients form the limit. By
`TauCeti.IsCompleteFiltration.toLimQuotients_bijective`, a family of classes compatible under the
reductions comes from a unique collection.

The components of a collection can also be read as series in the additive variable `x = q - z_m`.
The two variables are related by `q = z_m (1 - u)`, that is `x = -z_m u`. As `z_m` is a unit, this
change of variable in every order is an automorphism of the product
(`TauCeti.TaylorProduct.multiplicativeCoordinates`). It multiplies the coefficient of degree `k` in
order `m` by the unit `(-z_m) ^ k`, so it preserves the weighted filtration.

A topology on each `A_m(R)` gives the product topology on the coefficients: the product over `m` of
Mathlib's coefficientwise topologies on `A_m(R)⟦u⟧`, which are in the scope
`PowerSeries.WithPiTopology`. When the `A_m(R)` are discrete, every `P_{R,N}` is open, as only
finitely many coefficients have weight less than `N`.

## Main definitions

* `TauCeti.TaylorProduct R`: the universal Taylor product `∏_{m ≥ 1} A_m(R)⟦u⟧`.
* `TauCeti.TaylorProduct.coord m k j`: the reduced coordinate `γ_{m,k+1,j}`, an `R`-linear map.
* `TauCeti.TaylorProduct.constants R r`: the collection with the constant component `r m` in order
  `m`, as a ring homomorphism in `r`.
* `TauCeti.TaylorProduct.map f`: the ring homomorphism induced by a coefficient map `f : R →+* S`.
* `TauCeti.TaylorProduct.weightIdeal R N`: the weighted Taylor filtration `P_{R,N}`.
* `TauCeti.TaylorProduct.jetIndex N`, `TauCeti.TaylorProduct.jet N`: the index set and the vector
  of jet coordinates at precision `N`.
* `TauCeti.TaylorProduct.multiplicativeCoordinates R`: the change of variable `x = -z_m u` in every
  order `m`, as an `R`-algebra automorphism of `TaylorProduct R`.

## Main results

* `TauCeti.TaylorProduct.coord_apply`, `TauCeti.TaylorProduct.map_apply`,
  `TauCeti.TaylorProduct.mem_weightIdeal`, `TauCeti.TaylorProduct.mem_jetIndex`,
  `TauCeti.TaylorProduct.jet_apply`: the definitions unfolded.
* `TauCeti.TaylorProduct.coord_eq_coeff_modByMonic`: the reduced coordinates of the class of `g`
  are the coefficients of the remainder `g %ₘ Φ_m`.
* `TauCeti.TaylorProduct.ext_coord`, `TauCeti.TaylorProduct.exists_coord_eq`: a collection is
  determined by its reduced coordinates, and they can be prescribed.
* `TauCeti.TaylorProduct.coord_eq_zero_of_totient_le`,
  `TauCeti.TaylorProduct.coeff_eq_zero_iff_coord_eq_zero`: reduced coordinates beyond `φ(m)`
  vanish, and the others detect each coefficient.
* `TauCeti.TaylorProduct.coord_algebraMap`, `TauCeti.TaylorProduct.coord_one`,
  `TauCeti.TaylorProduct.coord_single_monomial`: coordinates of constant collections, and of a
  single monomial `a u ^ k` in one order.
* `TauCeti.TaylorProduct.coord_map`, `TauCeti.TaylorProduct.map_algebraMap`,
  `TauCeti.TaylorProduct.map_id`, `TauCeti.TaylorProduct.map_comp`,
  `TauCeti.TaylorProduct.map_map`: coefficient naturality and functoriality.
* `TauCeti.TaylorProduct.coord_constants_mul`, `TauCeti.TaylorProduct.map_constants`,
  `TauCeti.TaylorProduct.constants_injective`: multiplication by a collection of constants, and its
  behaviour under coefficient change; the constants are determined by the collection.
* `TauCeti.TaylorProduct.map_apply_inj`: an injective coefficient change is injective on each
  component.
* `TauCeti.TaylorProduct.mem_weightIdeal_iff_coeff_eq_zero`,
  `TauCeti.TaylorProduct.mem_weightIdeal_iff_coord_eq_zero`: the weight condition.
* `TauCeti.TaylorProduct.exists_sub_algebraMap_mul_mem_weightIdeal`: a collection whose jet
  coordinates at precision `N` are divisible by `r` is `r` times a collection, modulo `P_{R,N}`.
* `TauCeti.TaylorProduct.weightIdeal_eq_span`, `TauCeti.TaylorProduct.weightIdeal_antitone`,
  `TauCeti.TaylorProduct.weightIdeal_zero`, `TauCeti.TaylorProduct.weightIdeal_one`,
  `TauCeti.TaylorProduct.iInf_weightIdeal`: the filtration is principal, decreasing, starts at the
  whole product and meets in zero.
* `TauCeti.TaylorProduct.map_mem_weightIdeal`, `TauCeti.TaylorProduct.weightIdeal_le_comap`:
  coefficient change preserves the filtration, so it passes to the quotients by `P_{R,N}`.
* `TauCeti.TaylorProduct.finite_jetIndex`, `TauCeti.TaylorProduct.instFiniteJetIndex`,
  `TauCeti.TaylorProduct.instFintypeJetIndex`, `TauCeti.TaylorProduct.ker_jet`,
  `TauCeti.TaylorProduct.jet_surjective`: the jet coordinates are finitely many, also as a type,
  cut out exactly `P_{R,N}`, and take every value.
* `TauCeti.TaylorProduct.jet_map`: the jet coordinates of `map f x` are the images under `f` of
  those of `x`.
* `TauCeti.TaylorProduct.map_multiplicativeCoordinates`,
  `TauCeti.TaylorProduct.multiplicativeCoordinates_mem_weightIdeal_iff`: the change of variable
  commutes with coefficient change and preserves the weighted filtration.
* `TauCeti.TaylorProduct.mk_eq_mk_iff_coeff_eq`: the class modulo `P_{R,N}` records exactly the
  coefficients of weight less than `N`.
* `TauCeti.TaylorProduct.isCompleteFiltration_weightIdeal`: the weighted Taylor filtration is
  complete and separated, so the product is the limit of its finite Taylor quotients.
* `TauCeti.TaylorProduct.isOpen_weightIdeal`: for discrete `A_m(R)`, the ideal `P_{R,N}` is open in
  the product topology on the coefficients.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2, §5.1, (298)–(300), p. 59, and (304)–(305), with the inverse limit
  `P_R = lim_N P_R^N` after (305), p. 60.
-/

public section

open scoped Nat Polynomial

open Polynomial (cyclotomic)

namespace TauCeti

variable (R : Type*) [CommRing R]

/-- The universal Taylor product `∏_{m ≥ 1} A_m(R)⟦u⟧`, where `A_m(R) = R[q]/(Φ_m)` is the
universal cyclotomic algebra of order `m`. -/
abbrev TaylorProduct := ∀ m : ℕ+, PowerSeries (AdjoinRoot (cyclotomic (m : ℕ) R))

namespace TaylorProduct

variable {R}

/-- The reduced coordinate `γ_{m,k+1,j}`: the coefficient of `q ^ j` in the representative of
degree less than `φ(m)` of the coefficient of `u ^ k` in the order-`m` component. It is Mathlib's
coefficient map `IsAdjoinRootMonic.coeff` of `A_m(R)`, which is indexed by `ℕ` for every
coefficient ring. -/
noncomputable def coord (m : ℕ+) (k j : ℕ) : TaylorProduct R →ₗ[R] R :=
  (LinearMap.proj j).comp <|
    (AdjoinRoot.isAdjoinRootMonic _ (cyclotomic.monic (m : ℕ) R)).coeff.comp <|
      ((PowerSeries.coeff k).restrictScalars R).comp (LinearMap.proj m)

theorem coord_apply (m : ℕ+) (k j : ℕ) (x : TaylorProduct R) :
    coord m k j x = (AdjoinRoot.isAdjoinRootMonic _ (cyclotomic.monic (m : ℕ) R)).coeff
      (PowerSeries.coeff k (x m)) j := by
  simp [coord]

/-- If the coefficient of `u ^ k` in the order-`m` component is the class of `g`, its reduced
coordinates are the coefficients of the remainder `g %ₘ Φ_m`. -/
theorem coord_eq_coeff_modByMonic {m : ℕ+} {k : ℕ} {x : TaylorProduct R} {g : R[X]}
    (hg : AdjoinRoot.mk _ g = PowerSeries.coeff k (x m)) (j : ℕ) :
    coord m k j x = (g %ₘ cyclotomic m R).coeff j := by
  rw [coord_apply, ← hg]
  exact congrArg (·.coeff j) ((AdjoinRoot.isAdjoinRootMonic _ _).modByMonicHom_map g)

/-- Reduced coordinates beyond the rank `φ(m)` of `A_m(R)` vanish. -/
theorem coord_eq_zero_of_totient_le {m : ℕ+} {j : ℕ} (hj : φ m ≤ j) (k : ℕ)
    (x : TaylorProduct R) : coord m k j x = 0 := by
  rw [coord_apply]
  exact IsAdjoinRootMonic.coeff_apply_le _ _ _ (Polynomial.natDegree_cyclotomic_le.trans hj)

/-- The coefficient of `u ^ k` in the order-`m` component vanishes exactly when its reduced
coordinates `γ_{m,k+1,j}`, `j < φ(m)`, do. -/
theorem coeff_eq_zero_iff_coord_eq_zero {m : ℕ+} {k : ℕ} {x : TaylorProduct R} :
    PowerSeries.coeff k (x m) = 0 ↔ ∀ j < φ m, coord m k j x = 0 := by
  refine ⟨fun h j _ ↦ by rw [coord_apply, h, map_zero, Pi.zero_apply], fun h ↦ ?_⟩
  refine (AdjoinRoot.isAdjoinRootMonic _ (cyclotomic.monic (m : ℕ) R)).ext_elem fun j hj ↦ ?_
  rw [map_zero, Pi.zero_apply, ← coord_apply]
  exact h j (hj.trans_le Polynomial.natDegree_cyclotomic_le)

/-- **Coefficient extensionality.** Universal Taylor collections with the same reduced coordinates
`γ_{m,k+1,j}`, `j < φ(m)`, are equal. -/
theorem ext_coord {x y : TaylorProduct R}
    (h : ∀ (m : ℕ+) (k j : ℕ), j < φ m → coord m k j x = coord m k j y) : x = y := by
  rw [← sub_eq_zero]
  funext m
  ext k
  rw [Pi.zero_apply, map_zero]
  exact coeff_eq_zero_iff_coord_eq_zero.2 fun j hj ↦ by rw [map_sub, h m k j hj, sub_self]

/-- The one collection has `γ_{m,1,0} = 1` in every order `m`, and its other reduced coordinates
vanish. -/
@[simp]
theorem coord_one (m : ℕ+) (k j : ℕ) :
    coord m k j (1 : TaylorProduct R) = if k = 0 ∧ j = 0 then 1 else 0 := by
  nontriviality R
  -- Over a nonzero ring `A_m(R)` is nonzero, as `Φ_m` is monic of positive degree.
  have := (AdjoinRoot.nontrivial_iff_of_monic (cyclotomic.monic (m : ℕ) R)).2
    (Polynomial.degree_cyclotomic_pos _ R m.pos)
  rcases eq_or_ne k 0 with rfl | hk
  · simp [coord_apply, IsAdjoinRootMonic.coeff_one, Pi.single_apply]
  · simp [coord_apply, hk]

/-- The collection whose only nonzero component is the monomial `a u ^ k` in order `m` has the
reduced coordinates of `a` at `u ^ k` in order `m`, and its other reduced coordinates vanish. -/
theorem coord_single_monomial (m : ℕ+) (k : ℕ) (a : AdjoinRoot (cyclotomic (m : ℕ) R)) (m' : ℕ+)
    (k' j : ℕ) :
    coord m' k' j (Pi.single m (PowerSeries.monomial k a)) =
      if m' = m ∧ k' = k then
        (AdjoinRoot.isAdjoinRootMonic _ (cyclotomic.monic (m : ℕ) R)).coeff a j
      else 0 := by
  rw [coord_apply]
  rcases eq_or_ne m' m with rfl | hm
  · rw [Pi.single_eq_same, PowerSeries.coeff_monomial]
    split_ifs with h <;> simp_all
  · simp [hm]

/-- **Prescribed coordinates.** Any reduced coordinates `γ_{m,k+1,j}`, `j < φ(m)`, are those of a
universal Taylor collection. It is unique by `TauCeti.TaylorProduct.ext_coord`. -/
theorem exists_coord_eq (c : ℕ+ → ℕ → ℕ → R) :
    ∃ x : TaylorProduct R, ∀ (m : ℕ+) (k j : ℕ), j < φ m → coord m k j x = c m k j := by
  nontriviality R
  refine ⟨fun m ↦ PowerSeries.mk fun k ↦
    (AdjoinRoot.isAdjoinRootMonic _ (cyclotomic.monic (m : ℕ) R)).basis.equivFun.symm
      fun j ↦ c m k j, fun m k j hj ↦ ?_⟩
  rw [← Polynomial.natDegree_cyclotomic (m : ℕ) R] at hj
  rw [coord_apply, PowerSeries.coeff_mk, IsAdjoinRootMonic.coeff_apply_lt _ _ _ hj,
    ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

section Constants

variable (R) in
/-- The collections of constants: the component of order `m` of `constants R r` is the constant
`r m`. The constants may depend on the order; `algebraMap R (TaylorProduct R) r` is the collection
with the same constant `r` in all orders. -/
noncomputable def constants : (ℕ+ → R) →+* TaylorProduct R :=
  RingHom.pi fun m ↦ (algebraMap R _).comp (Pi.evalRingHom _ m)

@[simp]
theorem constants_apply (r : ℕ+ → R) (m : ℕ+) : constants R r m = algebraMap R _ (r m) :=
  (rfl)

@[simp]
theorem constants_const (r : R) : constants R (Function.const _ r) = algebraMap R _ r :=
  (rfl)

/-- Multiplication by a collection of constants multiplies the reduced coordinates of order `m` by
the constant of order `m`. -/
@[simp]
theorem coord_constants_mul (r : ℕ+ → R) (x : TaylorProduct R) (m : ℕ+) (k j : ℕ) :
    coord m k j (constants R r * x) = r m * coord m k j x := by
  simp [coord_apply, ← Algebra.smul_def]

/-- A collection of constants has `γ_{m,1,0} = r m` in order `m`, and its other reduced coordinates
vanish. -/
@[simp]
theorem coord_constants (r : ℕ+ → R) (m : ℕ+) (k j : ℕ) :
    coord m k j (constants R r) = if k = 0 ∧ j = 0 then r m else 0 := by
  simpa using coord_constants_mul r 1 m k j

/-- The constant collection `r` has `γ_{m,1,0} = r` in every order `m`, and its other reduced
coordinates vanish. -/
@[simp]
theorem coord_algebraMap (m : ℕ+) (k j : ℕ) (r : R) :
    coord m k j (algebraMap R (TaylorProduct R) r) = if k = 0 ∧ j = 0 then r else 0 := by
  rw [← constants_const, coord_constants, Function.const_apply]

variable (R) in
/-- A collection of constants determines the constants. -/
theorem constants_injective : Function.Injective (constants R) := fun r s h ↦
  funext fun m ↦ by simpa using congr(coord m 0 0 $h)

end Constants

section Map

variable {S T : Type*} [CommRing S] [CommRing T]

/-- The ring homomorphism `TaylorProduct R →+* TaylorProduct S` induced by a coefficient map
`f : R →+* S`. It applies `f` to the coefficients of each universal cyclotomic algebra, which is
possible since `f` sends `Φ_m` over `R` to `Φ_m` over `S`. -/
noncomputable def map (f : R →+* S) : TaylorProduct R →+* TaylorProduct S :=
  RingHom.pi fun m ↦ (PowerSeries.map
    (AdjoinRoot.map f _ _ (Polynomial.map_cyclotomic (m : ℕ) f).symm.dvd)).comp
      (Pi.evalRingHom _ m)

@[simp]
theorem map_apply (f : R →+* S) (x : TaylorProduct R) (m : ℕ+) :
    map f x m = PowerSeries.map
      (AdjoinRoot.map f _ _ (Polynomial.map_cyclotomic (m : ℕ) f).symm.dvd) (x m) := by
  simp [map]

/-- **Coefficient naturality.** The reduced coordinates of `map f x` are the images under `f` of
those of `x`. -/
@[simp]
theorem coord_map (f : R →+* S) (m : ℕ+) (k j : ℕ) (x : TaylorProduct R) :
    coord m k j (map f x) = f (coord m k j x) := by
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (PowerSeries.coeff k (x m))
  rw [coord_eq_coeff_modByMonic hp, coord_eq_coeff_modByMonic (g := p.map f)
    (by rw [map_apply, PowerSeries.coeff_map, ← hp, AdjoinRoot.map_mk])]
  -- Both sides are coefficients of remainders modulo `Φ_m`, which commute with `f`.
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f (cyclotomic.monic _ R),
    Polynomial.map_cyclotomic]

/-- Extension of coefficients applies the coefficient map to the constants of a collection. -/
@[simp]
theorem map_constants (f : R →+* S) (r : ℕ+ → R) :
    map f (constants R r) = constants S (f ∘ r) :=
  ext_coord fun m k j _ ↦ by simp [apply_ite f]

/-- Extension of coefficients carries constant collections to constant collections. -/
@[simp]
theorem map_algebraMap (f : R →+* S) (r : R) :
    map f (algebraMap R (TaylorProduct R) r) = algebraMap S (TaylorProduct S) (f r) := by
  rw [← constants_const, map_constants, Function.comp_const, constants_const]

@[simp]
theorem map_id : map (RingHom.id R) = RingHom.id (TaylorProduct R) :=
  RingHom.ext fun _ ↦ ext_coord fun _ _ _ _ ↦ by simp

theorem map_comp (g : S →+* T) (f : R →+* S) : map (g.comp f) = (map g).comp (map f) :=
  RingHom.ext fun _ ↦ ext_coord fun _ _ _ _ ↦ by simp

/-- Two successive coefficient changes are the change along the composite. -/
@[simp]
theorem map_map (g : S →+* T) (f : R →+* S) (x : TaylorProduct R) :
    map g (map f x) = map (g.comp f) x :=
  (RingHom.congr_fun (map_comp g f) x).symm

/-- An injective coefficient change is injective on each component. -/
theorem map_apply_inj {f : R →+* S} (hf : Function.Injective f) {x y : TaylorProduct R} {m : ℕ+} :
    map f x m = map f y m ↔ x m = y m := by
  rw [map_apply, map_apply]
  exact (PowerSeries.map_injective _ (AdjoinRoot.map_injective hf (cyclotomic.monic _ R)
    (Polynomial.map_cyclotomic (m : ℕ) f).symm)).eq_iff

end Map

section WeightIdeal

variable (R) in
/-- The weighted Taylor filtration `P_{R,N}` at precision `N`: the product over the orders `m` of
the ideals `(u ^ ⌊(N - 1) / m⌋)`. By `mem_weightIdeal_iff_coeff_eq_zero` these are the collections
whose coefficients of weight `m (k + 1) < N` vanish. -/
noncomputable def weightIdeal (N : ℕ) : Ideal (TaylorProduct R) :=
  Ideal.pi fun m ↦ Ideal.span {PowerSeries.X ^ ((N - 1) / (m : ℕ))}

/-- A collection lies in `P_{R,N}` exactly when its order-`m` component is divisible by
`u ^ ⌊(N - 1) / m⌋` for every `m`. -/
theorem mem_weightIdeal {N : ℕ} {x : TaylorProduct R} :
    x ∈ weightIdeal R N ↔ ∀ m : ℕ+, PowerSeries.X ^ ((N - 1) / (m : ℕ)) ∣ x m := by
  simp only [weightIdeal, Ideal.mem_pi, Ideal.mem_span_singleton]

/-- **The weight condition.** A collection lies in `P_{R,N}` exactly when its coefficients of
weight `m (k + 1) < N` vanish. -/
theorem mem_weightIdeal_iff_coeff_eq_zero {N : ℕ} {x : TaylorProduct R} :
    x ∈ weightIdeal R N ↔ ∀ (m : ℕ+) (k : ℕ), (m : ℕ) * (k + 1) < N →
      PowerSeries.coeff k (x m) = 0 := by
  rw [mem_weightIdeal]
  refine forall_congr' fun m ↦ ?_
  rw [PowerSeries.X_pow_dvd_iff]
  refine forall_congr' fun k ↦ imp_congr_left ?_
  have hm : 0 < (m : ℕ) * (k + 1) := Nat.mul_pos m.pos (Nat.succ_pos k)
  rw [← Nat.add_one_le_iff, Nat.le_div_iff_mul_le m.pos, mul_comm (k + 1)]
  omega

/-- A collection lies in `P_{R,N}` exactly when its reduced coordinates of weight
`m (k + 1) < N` vanish. -/
theorem mem_weightIdeal_iff_coord_eq_zero {N : ℕ} {x : TaylorProduct R} :
    x ∈ weightIdeal R N ↔ ∀ (m : ℕ+) (k j : ℕ), (m : ℕ) * (k + 1) < N → j < φ m →
      coord m k j x = 0 := by
  simp only [mem_weightIdeal_iff_coeff_eq_zero, coeff_eq_zero_iff_coord_eq_zero]
  exact forall₂_congr fun m k ↦ ⟨fun h j hk ↦ h hk j, fun h hk j ↦ h j hk⟩

/-- `P_{R,N}` is the principal ideal generated by the collection `(u ^ ⌊(N - 1) / m⌋)_m`. -/
theorem weightIdeal_eq_span (N : ℕ) :
    weightIdeal R N = Ideal.span {fun m : ℕ+ ↦ PowerSeries.X ^ ((N - 1) / (m : ℕ))} := by
  rw [weightIdeal, Ideal.pi_span]

/-- The weighted Taylor filtration decreases. -/
theorem weightIdeal_antitone : Antitone (weightIdeal R) := fun _ _ h _ hx ↦
  mem_weightIdeal_iff_coeff_eq_zero.2 fun m k hk ↦
    mem_weightIdeal_iff_coeff_eq_zero.1 hx m k (hk.trans_le h)

/-- `P_{R,1}` is the whole product: no coefficient has weight less than one. -/
@[simp]
theorem weightIdeal_one : weightIdeal R 1 = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ mem_weightIdeal_iff_coeff_eq_zero.2 fun m k hk ↦ by
    have : 0 < (m : ℕ) * (k + 1) := Nat.mul_pos m.pos (Nat.succ_pos k)
    omega

/-- `P_{R,0}` is the whole product. -/
@[simp]
theorem weightIdeal_zero : weightIdeal R 0 = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ mem_weightIdeal_iff_coeff_eq_zero.2 fun _ _ hk ↦
    absurd hk (Nat.not_lt_zero _)

/-- The weighted Taylor filtration meets in zero. -/
theorem iInf_weightIdeal : ⨅ N, weightIdeal R N = ⊥ := by
  refine eq_bot_iff.2 fun x hx ↦ (Ideal.mem_bot).2 ?_
  funext m
  ext k
  rw [Pi.zero_apply, map_zero]
  exact mem_weightIdeal_iff_coeff_eq_zero.1 (Ideal.mem_iInf.1 hx ((m : ℕ) * (k + 1) + 1)) m k
    (Nat.lt_succ_self _)

/-- **Coefficient change preserves the filtration.** `map f` sends `P_{R,N}` into `P_{S,N}`: it
applies a ring homomorphism to every coefficient, so vanishing coefficients stay zero. -/
theorem map_mem_weightIdeal {S : Type*} [CommRing S] (f : R →+* S) {N : ℕ} {x : TaylorProduct R}
    (hx : x ∈ weightIdeal R N) : map f x ∈ weightIdeal S N :=
  mem_weightIdeal_iff_coeff_eq_zero.2 fun m k hk ↦ by
    rw [map_apply, PowerSeries.coeff_map, mem_weightIdeal_iff_coeff_eq_zero.1 hx m k hk, map_zero]

/-- `P_{R,N}` lies in the preimage of `P_{S,N}` under `map f`, so `map f` passes to the quotients
`TaylorProduct R ⧸ P_{R,N} → TaylorProduct S ⧸ P_{S,N}` (`Ideal.quotientMap`). -/
theorem weightIdeal_le_comap {S : Type*} [CommRing S] (f : R →+* S) (N : ℕ) :
    weightIdeal R N ≤ (weightIdeal S N).comap (map f) :=
  fun _ ↦ map_mem_weightIdeal f

end WeightIdeal

section Jet

/-- The index set of the jet coordinates at precision `N`: the triples `(m, k, j)` of weight
`m (k + 1) < N` with `j < φ(m)`. -/
def jetIndex (N : ℕ) : Set (ℕ+ × ℕ × ℕ) :=
  {i | (i.1 : ℕ) * (i.2.1 + 1) < N ∧ i.2.2 < φ i.1}

/-- The weight `m (k + 1)` of the coefficient of `u ^ k` in order `m` is at least `m` and at least
`k + 1`. -/
theorem le_weight (m : ℕ+) (k : ℕ) : (m : ℕ) ≤ m * (k + 1) ∧ k + 1 ≤ m * (k + 1) :=
  ⟨Nat.le_mul_of_pos_right _ k.succ_pos, Nat.le_mul_of_pos_left _ m.pos⟩

@[simp, grind =]
theorem mem_jetIndex {N : ℕ} {i : ℕ+ × ℕ × ℕ} :
    i ∈ jetIndex N ↔ (i.1 : ℕ) * (i.2.1 + 1) < N ∧ i.2.2 < φ i.1 := by
  rw [jetIndex, Set.mem_ofPred_eq]

/-- There are finitely many jet coordinates at each precision. -/
theorem finite_jetIndex (N : ℕ) : (jetIndex N).Finite := by
  refine (((Set.finite_Iio N).preimage PNat.coe_injective.injOn).prod
    ((Set.finite_Iio N).prod (Set.finite_Iio N))).subset fun i hi ↦ ?_
  obtain ⟨hw, hj⟩ := mem_jetIndex.1 hi
  obtain ⟨h1, h2⟩ := le_weight i.1 i.2.1
  have h3 := Nat.totient_le (i.1 : ℕ)
  simp only [Set.mem_prod, Set.mem_preimage, Set.mem_Iio]
  omega

/-- The jet coordinates at each precision form a finite type. -/
instance instFiniteJetIndex (N : ℕ) : Finite (jetIndex N) :=
  (finite_jetIndex N).to_subtype

/-- The jet coordinates at each precision can be summed over, as in matrix products. -/
noncomputable instance instFintypeJetIndex (N : ℕ) : Fintype (jetIndex N) :=
  .ofFinite _

/-- The jet coordinate vector at precision `N`: the reduced coordinates `γ_{m,k+1,j}` of weight
`m (k + 1) < N`. -/
noncomputable def jet (N : ℕ) : TaylorProduct R →ₗ[R] jetIndex N → R :=
  LinearMap.pi fun i ↦ coord i.val.1 i.val.2.1 i.val.2.2

@[simp]
theorem jet_apply (N : ℕ) (x : TaylorProduct R) (i : jetIndex N) :
    jet N x i = coord i.val.1 i.val.2.1 i.val.2.2 x := by
  simp [jet]

/-- Coefficient change acts on the jet coordinates by applying the coefficient map to each. -/
theorem jet_map {S : Type*} [CommRing S] (f : R →+* S) (N : ℕ) (x : TaylorProduct R) :
    jet N (map f x) = f ∘ jet N x := by
  ext
  simp

/-- **The jet kernel.** The jet coordinate vector at precision `N` vanishes exactly on `P_{R,N}`. -/
theorem ker_jet (N : ℕ) :
    LinearMap.ker (jet (R := R) N) = (weightIdeal R N).restrictScalars R := by
  ext x
  rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, mem_weightIdeal_iff_coord_eq_zero,
    funext_iff]
  simp only [Pi.zero_apply, jet_apply, Subtype.forall, mem_jetIndex, Prod.forall, and_imp]

/-- **Every jet is realized.** Each vector of jet coordinates at precision `N` is the jet of a
universal Taylor collection: in each order, the coefficient of `u ^ k` with the prescribed
coordinates, and zero coordinates off the jet. -/
theorem jet_surjective (N : ℕ) : Function.Surjective (jet (R := R) N) := by
  classical
  intro v
  obtain ⟨x, hx⟩ := exists_coord_eq fun (m : ℕ+) (k j : ℕ) ↦
    if h : (m, k, j) ∈ jetIndex N then v ⟨_, h⟩ else 0
  refine ⟨x, funext fun i ↦ ?_⟩
  rw [jet_apply, hx _ _ _ (mem_jetIndex.1 i.property).2]
  exact dite_eq_left i.property

/-- If `r` divides the reduced coordinates of weight `m (k + 1) < N` of a collection, the collection
is `r` times another one modulo `P_{R,N}`. -/
theorem exists_sub_algebraMap_mul_mem_weightIdeal {N : ℕ} {r : R} {x : TaylorProduct R}
    (h : ∀ (m : ℕ+) (k j : ℕ), (m : ℕ) * (k + 1) < N → j < φ m → r ∣ coord m k j x) :
    ∃ y, x - algebraMap R _ r * y ∈ weightIdeal R N := by
  choose v hv using fun i : jetIndex N ↦ h i.val.1 i.val.2.1 i.val.2.2
    (mem_jetIndex.1 i.property).1 (mem_jetIndex.1 i.property).2
  obtain ⟨y, rfl⟩ := jet_surjective N v
  refine ⟨y, ?_⟩
  rw [← Submodule.restrictScalars_mem R, ← ker_jet, LinearMap.mem_ker, map_sub, sub_eq_zero,
    ← Algebra.smul_def, map_smul]
  exact funext fun i ↦ (jet_apply N x i).trans (hv i)

end Jet

section MultiplicativeCoordinates

variable (R) in
/-- **From the additive to the multiplicative variable.** The `R`-algebra automorphism of the
universal Taylor product which substitutes `x = -z_m u` in the component of order `m`, for every
`m`. It turns a collection of series in `x = q - z_m` into the collection of the same series in the
variable `u` with `q = z_m (1 - u)`. -/
noncomputable def multiplicativeCoordinates : TaylorProduct R ≃ₐ[R] TaylorProduct R :=
  AlgEquiv.piCongrRight fun m ↦ (FormalCoordinate.homothety
    (Polynomial.isUnit_root_adjoinRoot_cyclotomic R m).neg.unit).substAlgEquiv.restrictScalars R

@[simp]
theorem multiplicativeCoordinates_apply (x : TaylorProduct R) (m : ℕ+) :
    multiplicativeCoordinates R x m =
      PowerSeries.rescale (-AdjoinRoot.root (cyclotomic (m : ℕ) R)) (x m) := by
  simp [multiplicativeCoordinates, FormalCoordinate.substAlgEquiv_homothety_apply,
    -FormalCoordinate.substAlgEquiv_apply]

/-- The inverse change of variable is `u = -z_m⁻¹ x`, where `z_m⁻¹ = z_m ^ (m - 1)`. -/
@[simp]
theorem multiplicativeCoordinates_symm_apply (x : TaylorProduct R) (m : ℕ+) :
    (multiplicativeCoordinates R).symm x m =
      PowerSeries.rescale (-AdjoinRoot.root (cyclotomic (m : ℕ) R) ^ ((m : ℕ) - 1)) (x m) := by
  suffices h : (multiplicativeCoordinates R).symm x = fun m : ℕ+ ↦
      PowerSeries.rescale (-AdjoinRoot.root (cyclotomic (m : ℕ) R) ^ ((m : ℕ) - 1)) (x m) by
    rw [h]
  rw [AlgEquiv.symm_apply_eq]
  funext m
  rw [multiplicativeCoordinates_apply, PowerSeries.rescale_rescale, neg_mul_neg,
    pow_sub_one_mul m.ne_zero, Polynomial.root_adjoinRoot_cyclotomic_pow_eq_one,
    PowerSeries.rescale_one, RingHom.id_apply]

/-- The change of variable commutes with coefficient change. -/
theorem map_multiplicativeCoordinates {S : Type*} [CommRing S] (f : R →+* S)
    (x : TaylorProduct R) :
    map f (multiplicativeCoordinates R x) = multiplicativeCoordinates S (map f x) := by
  funext m
  ext k
  simp [PowerSeries.coeff_rescale]

/-- The change of variable preserves the weighted Taylor filtration. -/
@[simp]
theorem multiplicativeCoordinates_mem_weightIdeal_iff {N : ℕ} {x : TaylorProduct R} :
    multiplicativeCoordinates R x ∈ weightIdeal R N ↔ x ∈ weightIdeal R N := by
  have h (m : ℕ+) (k : ℕ) :=
    ((Polynomial.isUnit_root_adjoinRoot_cyclotomic R m).neg.pow k).mul_right_eq_zero
      (b := PowerSeries.coeff k (x m))
  simp [mem_weightIdeal_iff_coeff_eq_zero, PowerSeries.coeff_rescale, h]

end MultiplicativeCoordinates

section Reconstruction

/-- **The finite Taylor quotients.** Two collections have the same class modulo `P_{R,N}` exactly
when their coefficients of weight `m (k + 1) < N` agree. -/
theorem mk_eq_mk_iff_coeff_eq {N : ℕ} {x x' : TaylorProduct R} :
    Ideal.Quotient.mk (weightIdeal R N) x = Ideal.Quotient.mk _ x' ↔
      ∀ (m : ℕ+) (k : ℕ), (m : ℕ) * (k + 1) < N →
        PowerSeries.coeff k (x m) = PowerSeries.coeff k (x' m) := by
  simp only [Ideal.Quotient.eq, mem_weightIdeal_iff_coeff_eq_zero, Pi.sub_apply, map_sub,
    sub_eq_zero]

/-- **Reconstruction from the finite Taylor quotients.** The weighted Taylor filtration is complete
and separated. In a sequence whose consecutive terms agree modulo deeper and deeper `P_{R,N}`, the
coefficient of weight `m (k + 1)` is constant from precision `m (k + 1) + 1` on, and these
coefficients form the limit. Hence, by `IsCompleteFiltration.toLimQuotients_bijective`, the
product is the inverse limit `P_R = lim_N P_R^N` of its finite Taylor quotients. -/
theorem isCompleteFiltration_weightIdeal : IsCompleteFiltration (weightIdeal R) where
  antitone := weightIdeal_antitone
  eq_zero_of_forall_mem x hx := by
    rw [← Submodule.mem_bot (TaylorProduct R), ← iInf_weightIdeal]
    exact Submodule.mem_iInf _ |>.2 hx
  exists_limit x hx := by
    refine ⟨fun m ↦ PowerSeries.mk fun k ↦ PowerSeries.coeff k (x ((m : ℕ) * (k + 1) + 1) m),
      fun n ↦ mem_weightIdeal_iff_coeff_eq_zero.2 fun m k hk ↦ ?_⟩
    rw [Pi.sub_apply, map_sub, PowerSeries.coeff_mk, sub_eq_zero]
    -- The coefficient is constant along the sequence from precision `m (k + 1) + 1` on.
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hk
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [ih (by omega)]
      refine (sub_eq_zero.1 ?_).symm
      rw [← map_sub, ← Pi.sub_apply]
      exact mem_weightIdeal_iff_coeff_eq_zero.1 (hx _) m k (by omega)

end Reconstruction

section Topology

open scoped PowerSeries.WithPiTopology in
/-- When the `A_m(R)` are discrete, `P_{R,N}` is open in the product topology on the
coefficients. -/
theorem isOpen_weightIdeal [∀ m : ℕ+, TopologicalSpace (AdjoinRoot (cyclotomic (m : ℕ) R))]
    [∀ m : ℕ+, DiscreteTopology (AdjoinRoot (cyclotomic (m : ℕ) R))] (N : ℕ) :
    IsOpen (weightIdeal R N : Set (TaylorProduct R)) := by
  -- Finitely many coefficients have weight less than `N`, and `P_{R,N}` is where they vanish.
  have hfin : {p : ℕ+ × ℕ | (p.1 : ℕ) * (p.2 + 1) < N}.Finite :=
    ((finite_jetIndex N).image fun i ↦ (i.1, i.2.1)).subset fun p hp ↦
      ⟨(p.1, p.2, 0), mem_jetIndex.2 ⟨hp, Nat.totient_pos.2 p.1.pos⟩, rfl⟩
  have h : (weightIdeal R N : Set (TaylorProduct R)) =
      ⋂ p ∈ {p : ℕ+ × ℕ | (p.1 : ℕ) * (p.2 + 1) < N},
        (fun x : TaylorProduct R ↦ PowerSeries.coeff p.2 (x p.1)) ⁻¹' {0} := by
    ext x
    simp [mem_weightIdeal_iff_coeff_eq_zero]
  rw [h]
  exact hfin.isOpen_biInter fun p _ ↦ (isOpen_discrete _).preimage
    ((PowerSeries.WithPiTopology.continuous_coeff _ p.2).comp (continuous_apply p.1))

end Topology

end TaylorProduct

end TauCeti
