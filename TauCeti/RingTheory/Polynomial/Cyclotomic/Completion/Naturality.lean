/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.RingTheory.Polynomial.Cyclotomic.AdjoinRoot
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Map
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Basic

/-!
# Naturality of root evaluation and Taylor expansion

Root evaluation `TauCeti.CycloCompletion.evalRoot` and the additive Taylor expansion
`TauCeti.CycloCompletion.taylorAt` of Habiro's cyclotomic completion `R[q]^S` are natural in each
of their inputs. The equations below hold for all completed elements, not only for polynomials:

* **Root algebras.** An `R`-algebra map `g : B →ₐ[R] B'` carries evaluation at a root `ζ` of `Φ_n`
  to evaluation at `g ζ`, and the Taylor expansion at `ζ` to the expansion at `g ζ` after `g` is
  applied to the coefficients. So an automorphism of `B` fixing `ζ` fixes every value and every
  Taylor coefficient at `ζ`, and an automorphism permuting the roots of `Φ_n` permutes the
  corresponding expansions. Every Taylor expansion is the image of the expansion at the universal
  root of `AdjoinRoot (cyclotomic n R)`.
* **Coefficients.** For an `R`-algebra `R'` and an `R'`-algebra `B` over `R`, evaluating or
  expanding the coefficient change `CycloCompletion.map (algebraMap R R') S x` at `ζ` over `R'` is
  evaluating or expanding `x` at `ζ` over `R`.
* **Both together.** Ring maps `φ : R →+* R'` and `ψ : B →+* B'` compatible with the algebra
  structures carry the expansion of `x` at `ζ` to the expansion of `CycloCompletion.map φ S x` at
  `ψ ζ`. The two cases above are those of an identity map. For an automorphism `σ` of `R = B`,
  conjugating the coefficients of `x` by `σ` conjugates the root of the expansion.
* **Orders.** For `T ⊆ S` and `n ∈ T`, the restriction `R[q]^S → R[q]^T` changes neither the value
  nor the Taylor expansion at a root of `Φ_n`.
* **Changes of `q`.** An `R`-algebra map `ψ` from `R[q]^S` to `B` or to `B⟦X⟧`, continuous or not,
  is determined by `ψ q` as soon as `ψ q`, respectively its constant coefficient, is a root `η` of
  some `Φ_n`, `n ∈ S`. In the first case `ψ` is evaluation at `η`. In the second case it is the
  Taylor expansion at `η` followed by the substitution of `ψ q - η` for the variable. Taking for
  `ψ` an algebra map `R[q]^S → R[q]^T` followed by the evaluation or the Taylor expansion at a root
  `ζ` gives the evaluation and Taylor equations of a change of `q` whose value at `ζ` is a root of
  some `Φ_n`, `n ∈ S`, such as the power maps.

## Main results

* `TauCeti.CycloCompletion.algHom_eq_evalRoot`,
  `TauCeti.CycloCompletion.algHom_apply_eq_subst_taylorAt`: algebra maps to `B` and to `B⟦X⟧` as
  root evaluations and as substitutions into Taylor expansions.
* `TauCeti.CycloCompletion.ringHom_ext_of_cyclotomic_mem`: ring maps out of `R[q]^S` to a ring
  Hausdorff for an ideal containing the image of some `Φ_n` are determined on `R` and at `q`.
* `TauCeti.CycloCompletion.evalRoot_map`, `TauCeti.CycloCompletion.taylorAt_map`: naturality for
  compatible maps of the coefficient ring and the root algebra.
* `TauCeti.CycloCompletion.evalRoot_algHom_apply`, `TauCeti.CycloCompletion.taylorAt_algHom_apply`:
  naturality in the root algebra.
* `TauCeti.CycloCompletion.evalRoot_pi_apply`, `TauCeti.CycloCompletion.map_evalRingHom_taylorAt`,
  `TauCeti.CycloCompletion.coeff_taylorAt_pi_apply`:
  the components of the value and of the Taylor expansion at a root in a product algebra are those
  at its components.
* `TauCeti.CycloCompletion.taylorAt_eq_map_taylorAt_root`: every Taylor expansion at a root of
  `Φ_n` is the image of the expansion at the universal root.
* `TauCeti.CycloCompletion.map_taylorAt_root`: an `R`-algebra map `B →ₐ[R] B'`, extended to
  `B[X]/(Φ_n) → B'[X]/(Φ_n)`, carries the expansion at the root to the expansion at the root.
* `TauCeti.CycloCompletion.evalRoot_map_algebraMap`,
  `TauCeti.CycloCompletion.taylorAt_map_algebraMap`: naturality in the coefficient ring.
* `TauCeti.CycloCompletion.evalRoot_restrict`, `TauCeti.CycloCompletion.taylorAt_restrict`:
  naturality in the set of orders.
* `TauCeti.CycloCompletion.taylorAt_eq_zero_iff_restrict_eq_zero`: if the expansion of `R[q]^T` at
  a root of `Φ_n` is injective, an element of `R[q]^S` has zero expansion there exactly when it
  restricts to `0` on `T`.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §1 and §3.1.
-/

public section

open Polynomial
open scoped PowerSeries

namespace TauCeti.CycloCompletion

open PolyFamilyLimit

variable {R : Type*} [CommRing R] {S : Set ℕ} {n : ℕ} {B B' : Type*}

section RingHom

variable {R' : Type*} [CommRing R'] {φ : R →+* R'} (hn : n ∈ S)

/-- The residue modulo `Φ_n ^ k` of the coefficient change of `x` is the image of a residue of
`x`. -/
private theorem proj_cyclotomic_pow_map {k : ℕ} {x : CycloCompletion R S} {p : R[X]}
    (hp : proj (⟨cyclotomic n R ^ k, cyclotomic_pow_mem_cycloIndex hn k⟩ : cycloIndex R S) x =
      AdjoinRoot.mk (cyclotomic n R ^ k) p) :
    proj (⟨cyclotomic n R' ^ k, cyclotomic_pow_mem_cycloIndex hn k⟩ : cycloIndex R' S)
        (map φ S x) = AdjoinRoot.mk (cyclotomic n R' ^ k) (p.map φ) := by
  rw [proj_map φ (f := ⟨cyclotomic n R ^ k, cyclotomic_pow_mem_cycloIndex hn k⟩)
    (by rw [Polynomial.map_pow, map_cyclotomic]), hp, AdjoinRoot.map_mk]

/-- **Evaluation is natural in the coefficients and the root algebra together.** If the ring maps
`φ : R →+* R'` and `ψ : B →+* B'` are compatible with the algebra structures, evaluating the image
of `x` under `φ` at `ψ ζ` is applying `ψ` to the value of `x` at `ζ`. -/
theorem evalRoot_map [Semiring B] [Semiring B'] [Algebra R B] [Algebra R' B'] {ψ : B →+* B'}
    (h : (algebraMap R' B').comp φ = ψ.comp (algebraMap R B)) {ζ : B}
    (hζ : aeval ζ (cyclotomic n R) = 0) (x : CycloCompletion R S) :
    evalRoot hn (ψ ζ)
        (by rw [← map_cyclotomic n φ, ← map_aeval_eq_aeval_map h, hζ, map_zero]) (map φ S x) =
      ψ (evalRoot hn ζ hζ x) := by
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective
    (proj (⟨cyclotomic n R ^ 1, cyclotomic_pow_mem_cycloIndex hn 1⟩ : cycloIndex R S) x)
  rw [evalRoot_eq_aeval_of_proj_eq_mk hn _ _ (dvd_pow_self _ one_ne_zero)
      (proj_cyclotomic_pow_map hn hp.symm),
    evalRoot_eq_aeval_of_proj_eq_mk hn ζ _ (dvd_pow_self _ one_ne_zero) hp.symm,
    map_aeval_eq_aeval_map h]

/-- **The Taylor expansion is natural in the coefficients and the root algebra together.** If the
ring maps `φ : R →+* R'` and `ψ : B →+* B'` are compatible with the algebra structures, the
expansion of the image of `x` under `φ` at `ψ ζ` is the expansion of `x` at `ζ` with `ψ` applied to
its coefficients. For an automorphism `φ = ψ` of `R = B`, conjugating the coefficients of `x`
conjugates the root and the coefficients of the expansion. -/
theorem taylorAt_map [CommRing B] [CommRing B'] [Algebra R B] [Algebra R' B'] {ψ : B →+* B'}
    (h : (algebraMap R' B').comp φ = ψ.comp (algebraMap R B)) {ζ : B}
    (hζ : aeval ζ (cyclotomic n R) = 0) (x : CycloCompletion R S) :
    taylorAt hn (ψ ζ)
        (by rw [← map_cyclotomic n φ, ← map_aeval_eq_aeval_map h, hζ, map_zero]) (map φ S x) =
      PowerSeries.map ψ (taylorAt hn ζ hζ x) := by
  ext k
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective
    (proj (⟨cyclotomic n R ^ (k + 1), cyclotomic_pow_mem_cycloIndex hn (k + 1)⟩ : cycloIndex R S) x)
  rw [PowerSeries.coeff_map,
    coeff_taylorAt_of_proj_eq_mk hn _ _ dvd_rfl (proj_cyclotomic_pow_map hn hp.symm),
    coeff_taylorAt_of_proj_eq_mk hn ζ _ dvd_rfl hp.symm, hasseDeriv_map,
    map_aeval_eq_aeval_map h]

end RingHom

section RootAlgebra

section Eval

variable [Semiring B] [Semiring B'] [Algebra R B] [Algebra R B'] (hn : n ∈ S) {ζ : B}
  (hζ : aeval ζ (cyclotomic n R) = 0) (g : B →ₐ[R] B')

/-- An `R`-algebra map `g` of root algebras carries evaluation at `ζ` to evaluation at `g ζ`. -/
theorem evalRoot_algHom_apply (x : CycloCompletion R S) :
    evalRoot hn (g ζ) (by rw [aeval_algHom_apply, hζ, map_zero]) x = g (evalRoot hn ζ hζ x) := by
  simpa using evalRoot_map (φ := RingHom.id R) (ψ := (g : B →+* B')) hn (by simp) hζ x

/-- A root `ζ` of `Φ_n` in a product algebra `∏ i, C i` is a family of roots `ζ i`, and the
component at `i` of the value at `ζ` is the value at `ζ i`. -/
@[simp]
theorem evalRoot_pi_apply {ι : Type*} {C : ι → Type*} [∀ i, Semiring (C i)]
    [∀ i, Algebra R (C i)] {ζ : ∀ i, C i} (hζ : aeval ζ (cyclotomic n R) = 0)
    (x : CycloCompletion R S) (i : ι) :
    evalRoot hn ζ hζ x i =
      evalRoot hn (ζ i) (by rw [← aeval_pi_apply₂, hζ, Pi.zero_apply]) x := by
  simpa using (evalRoot_map (φ := RingHom.id R) (ψ := Pi.evalRingHom C i) hn (by ext; simp) hζ
    x).symm

end Eval

section Taylor

variable [CommRing B] [CommRing B'] [Algebra R B] [Algebra R B'] (hn : n ∈ S) {ζ : B}
  (hζ : aeval ζ (cyclotomic n R) = 0)

/-- An `R`-algebra map `g` of root algebras carries the Taylor expansion at `ζ` to the expansion
at `g ζ`, applying `g` to every coefficient. -/
theorem taylorAt_algHom_apply (g : B →ₐ[R] B') (x : CycloCompletion R S) :
    taylorAt hn (g ζ) (by rw [aeval_algHom_apply, hζ, map_zero]) x =
      PowerSeries.map (g : B →+* B') (taylorAt hn ζ hζ x) := by
  simpa using taylorAt_map (φ := RingHom.id R) (ψ := (g : B →+* B')) hn (by simp) hζ x

/-- A root `ζ` of `Φ_n` in a product algebra `∏ i, C i` is a family of roots `ζ i`, and the
component at `i` of the Taylor expansion at `ζ` is the expansion at `ζ i`. -/
@[simp]
theorem map_evalRingHom_taylorAt {ι : Type*} {C : ι → Type*} [∀ i, CommRing (C i)]
    [∀ i, Algebra R (C i)] {ζ : ∀ i, C i} (hζ : aeval ζ (cyclotomic n R) = 0)
    (x : CycloCompletion R S) (i : ι) :
    PowerSeries.map (Pi.evalRingHom C i) (taylorAt hn ζ hζ x) =
      taylorAt hn (ζ i) (by rw [← aeval_pi_apply₂, hζ, Pi.zero_apply]) x := by
  simpa using (taylorAt_map (φ := RingHom.id R) (ψ := Pi.evalRingHom C i) hn (by ext; simp) hζ
    x).symm

/-- The component at `i` of a coefficient of the Taylor expansion at a root `ζ` of `Φ_n` in a
product algebra is the coefficient of the expansion at `ζ i`. -/
@[simp]
theorem coeff_taylorAt_pi_apply {ι : Type*} {C : ι → Type*} [∀ i, CommRing (C i)]
    [∀ i, Algebra R (C i)] {ζ : ∀ i, C i} (hζ : aeval ζ (cyclotomic n R) = 0)
    (x : CycloCompletion R S) (k : ℕ) (i : ι) :
    PowerSeries.coeff k (taylorAt hn ζ hζ x) i =
      PowerSeries.coeff k (taylorAt hn (ζ i) (by rw [← aeval_pi_apply₂, hζ, Pi.zero_apply]) x) := by
  rw [← map_evalRingHom_taylorAt hn hζ, PowerSeries.coeff_map, Pi.evalRingHom_apply]

/-- The Taylor expansion at a root `ζ` of `Φ_n` is the image of the Taylor expansion at the
universal root of `AdjoinRoot (cyclotomic n R)` under the evaluation of that quotient at `ζ`. -/
theorem taylorAt_eq_map_taylorAt_root (x : CycloCompletion R S) :
    taylorAt hn ζ hζ x =
      PowerSeries.map ((AdjoinRoot.algHomEquiv B (cyclotomic n R)).symm ⟨ζ, hζ⟩ :
          AdjoinRoot (cyclotomic n R) →+* B)
        (taylorAt hn (AdjoinRoot.root (cyclotomic n R))
          (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) x) := by
  rw [← taylorAt_algHom_apply]
  simp only [AdjoinRoot.algHomEquiv_symm_apply_root]

/-- Extending an `R`-algebra map `g : B →ₐ[R] B'` to the full cyclotomic algebras by fixing the
root carries the Taylor expansion at the root of `Φ_n` over `B` to the one over `B'`. -/
theorem map_taylorAt_root (g : B →ₐ[R] B') (x : CycloCompletion R S) :
    PowerSeries.map (AdjoinRoot.map (g : B →+* B') _ _ (map_cyclotomic n (g : B →+* B')).symm.dvd)
        (taylorAt hn _ (aeval_root_cyclotomic R B n) x) =
      taylorAt hn _ (aeval_root_cyclotomic R B' n) x := by
  have h := taylorAt_algHom_apply hn (aeval_root_cyclotomic R B n)
    (AdjoinRoot.mapAlgHom g _ _ (map_cyclotomic n (g : B →+* B')).symm.dvd) x
  simp only [AdjoinRoot.coe_mapAlgHom, AdjoinRoot.map_root] at h
  exact h.symm

end Taylor

end RootAlgebra

section Coefficients

variable {R' : Type*} [CommRing R'] [Algebra R R'] (hn : n ∈ S)

/-- Evaluation commutes with coefficient change: evaluating the image of `x` in `R'[q]^S` at `ζ` is
evaluating `x` at `ζ`. -/
@[simp]
theorem evalRoot_map_algebraMap [Semiring B] [Algebra R' B] [Algebra R B] [IsScalarTower R R' B]
    {ζ : B} (hζ : aeval ζ (cyclotomic n R') = 0) (x : CycloCompletion R S) :
    evalRoot hn ζ hζ (map (algebraMap R R') S x) =
      evalRoot hn ζ (by rwa [← map_cyclotomic n (algebraMap R R'), aeval_map_algebraMap] at hζ)
        x := by
  simpa using evalRoot_map (ψ := RingHom.id B) hn (IsScalarTower.algebraMap_eq R R' B).symm
    (by rwa [← map_cyclotomic n (algebraMap R R'), aeval_map_algebraMap] at hζ) x

/-- The Taylor expansion commutes with coefficient change: expanding the image of `x` in
`R'[q]^S` at `ζ` is expanding `x` at `ζ`. -/
@[simp]
theorem taylorAt_map_algebraMap [CommRing B] [Algebra R' B] [Algebra R B] [IsScalarTower R R' B]
    {ζ : B} (hζ : aeval ζ (cyclotomic n R') = 0) (x : CycloCompletion R S) :
    taylorAt hn ζ hζ (map (algebraMap R R') S x) =
      taylorAt hn ζ (by rwa [← map_cyclotomic n (algebraMap R R'), aeval_map_algebraMap] at hζ)
        x := by
  simpa using taylorAt_map (ψ := RingHom.id B) hn (IsScalarTower.algebraMap_eq R R' B).symm
    (by rwa [← map_cyclotomic n (algebraMap R R'), aeval_map_algebraMap] at hζ) x

end Coefficients

section ChangeOfVariable

/-- An `R`-algebra map from `R[q]^S` sending `q` to a root `η` of `Φ_n`, `n ∈ S`, is evaluation at
`η`. Continuity is not assumed. -/
theorem algHom_eq_evalRoot [Semiring B] [Algebra R B] (ψ : CycloCompletion R S →ₐ[R] B)
    (hn : n ∈ S) {η : B} (hη : ψ (fromPoly R S X) = η) (h : aeval η (cyclotomic n R) = 0) :
    ψ = evalRoot hn η h := by
  have hψ (p : R[X]) : ψ (fromPoly R S p) = aeval η p :=
    AlgHom.congr_fun (φ₁ := ψ.comp (fromPoly R S)) (Polynomial.algHom_ext (by simp [hη])) p
  ext x
  obtain ⟨p, c, -, rfl⟩ :=
    exists_eq_fromPoly_add_mul (⟨cyclotomic n R, cyclotomic_mem_cycloIndex hn⟩ : cycloIndex R S) x
  simp only [map_add, map_mul, hψ, evalRoot_fromPoly, h, zero_mul]

/-- Two ring homomorphisms from `R[q]^S` to a ring `T` which is Hausdorff for an ideal `I` agree
once they agree on `R` and at `q` and send `Φ_n`, for some `n ∈ S`, into `I`. Continuity is not
assumed. -/
theorem ringHom_ext_of_cyclotomic_mem {T : Type*} [CommRing T] (I : Ideal T) [IsHausdorff I T]
    {φ ψ : CycloCompletion R S →+* T} (hn : n ∈ S)
    (hR : ∀ r, φ (algebraMap R _ r) = ψ (algebraMap R _ r))
    (hX : φ (fromPoly R S X) = ψ (fromPoly R S X))
    (hI : φ (fromPoly R S (cyclotomic n R)) ∈ I) : φ = ψ := by
  have h (p : R[X]) : φ (fromPoly R S p) = ψ (fromPoly R S p) :=
    RingHom.congr_fun (f := φ.comp (fromPoly R S : R[X] →+* _))
      (g := ψ.comp (fromPoly R S : R[X] →+* _))
      (Polynomial.ringHom_ext (fun r ↦ by simpa [fromPoly_C] using hR r) (by simpa using hX)) p
  refine RingHom.ext fun x ↦ (IsHausdorff.eq_iff_smodEq (I := I)).2 fun k ↦ ?_
  obtain ⟨p, c, -, rfl⟩ := exists_eq_fromPoly_add_mul
    ((⟨cyclotomic n R, cyclotomic_mem_cycloIndex hn⟩ : cycloIndex R S) ^ k) x
  -- `φ` and `ψ` agree on polynomials, so their difference at `p + Φ_n ^ k * c` is a multiple of
  -- `φ Φ_n ^ k`.
  have hdiff : φ (fromPoly R S p + fromPoly R S (cyclotomic n R ^ k) * c) -
      ψ (fromPoly R S p + fromPoly R S (cyclotomic n R ^ k) * c) =
        φ (fromPoly R S (cyclotomic n R)) ^ k * (φ c - ψ c) := by
    simp only [map_add, map_mul, map_pow, h]
    ring
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, SubmonoidClass.coe_pow, hdiff]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hI k)

open PowerSeries.WithPiTopology in
/-- An `R`-algebra map `ψ` from `R[q]^S` to `B⟦X⟧` such that the constant coefficient `η` of `ψ q`
is a root of `Φ_n`, `n ∈ S`, is the Taylor expansion at `η` with `ψ q - η` substituted for its
variable. Continuity is not assumed. -/
theorem algHom_apply_eq_subst_taylorAt [CommRing B] [Algebra R B]
    (ψ : CycloCompletion R S →ₐ[R] B⟦X⟧) (hn : n ∈ S) {η : B}
    (hη : PowerSeries.constantCoeff (ψ (fromPoly R S X)) = η) (h : aeval η (cyclotomic n R) = 0)
    (x : CycloCompletion R S) :
    ψ x = (taylorAt hn η h x).subst (ψ (fromPoly R S X) - PowerSeries.C η) := by
  have hs : PowerSeries.HasSubst (ψ (fromPoly R S X) - PowerSeries.C η) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hη])
  let φ : CycloCompletion R S →ₐ[R] B⟦X⟧ :=
    ((PowerSeries.substAlgHom hs).restrictScalars R).comp (taylorAt hn η h)
  have hφ (y) : φ y = (taylorAt hn η h y).subst (ψ (fromPoly R S X) - PowerSeries.C η) :=
    congrFun (PowerSeries.coe_substAlgHom hs) _
  -- For the discrete topology on `B`, the map `φ` is continuous for the coefficientwise topology,
  -- which is linear, so `φ` is determined by its value at `q`.
  let _ : UniformSpace B := ⊥
  have : IsLinearTopology B⟦X⟧ B⟦X⟧ :=
    inferInstanceAs (IsLinearTopology (MvPowerSeries Unit B) (MvPowerSeries Unit B))
  have hc : Continuous φ := by
    rw [funext hφ]
    exact (MvPowerSeries.continuous_subst hs.const).comp (continuous_taylorAt hn η h)
  rw [← hφ, algHom_ext_of_continuous_left hc (φ₂ := ψ)]
  simp [φ, PowerSeries.substAlgHom_coe, -Polynomial.coe_add]

end ChangeOfVariable

section Orders

variable {T : Set ℕ} (hTS : T ⊆ S) (hn : n ∈ T)

section Eval

variable [Semiring B] [Algebra R B] {ζ : B} (hζ : aeval ζ (cyclotomic n R) = 0)

/-- Restriction to a smaller set of orders containing `n` does not change the value at a root of
`Φ_n`. -/
@[simp]
theorem evalRoot_restrict (x : CycloCompletion R S) :
    evalRoot hn ζ hζ (restrict R hTS x) = evalRoot (hTS hn) ζ hζ x :=
  AlgHom.congr_fun
    (algHom_eq_evalRoot ((evalRoot hn ζ hζ).comp (restrict R hTS)) (hTS hn) (by simp) hζ) x

end Eval

variable [CommRing B] [Algebra R B] {ζ : B} (hζ : aeval ζ (cyclotomic n R) = 0)

/-- Restriction to a smaller set of orders containing `n` does not change the Taylor expansion at
a root of `Φ_n`. -/
@[simp]
theorem taylorAt_restrict (x : CycloCompletion R S) :
    taylorAt hn ζ hζ (restrict R hTS x) = taylorAt (hTS hn) ζ hζ x := by
  simpa [← PowerSeries.map_algebraMap_eq_subst_X] using
    algHom_apply_eq_subst_taylorAt ((taylorAt hn ζ hζ).comp (restrict R hTS)) (hTS hn) (η := ζ)
      (by simp) hζ x

variable {hn hζ} in
/-- Let `n ∈ T ⊆ S`, and suppose that the Taylor expansion of `R[q]^T` at a root of `Φ_n` is
injective. Then an element of `R[q]^S` has zero Taylor expansion at that root exactly when it
restricts to `0` on `T`. Sufficient conditions for injectivity, for `T` connected over `R`, are in
`TauCeti.CycloCompletion.taylorAt_injective` and
`TauCeti.CycloCompletion.taylorAt_injective_of_irreducible`. -/
theorem taylorAt_eq_zero_iff_restrict_eq_zero (h : Function.Injective (taylorAt hn ζ hζ))
    {x : CycloCompletion R S} :
    taylorAt (hTS hn) ζ hζ x = 0 ↔ restrict R hTS x = 0 := by
  rw [← taylorAt_restrict hTS hn, map_eq_zero_iff _ h]

end Orders

end TauCeti.CycloCompletion
