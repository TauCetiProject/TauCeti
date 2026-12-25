/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
* **Orders.** For `T ⊆ S` and `n ∈ T`, the restriction `R[q]^S → R[q]^T` changes neither the value
  nor the Taylor expansion at a root of `Φ_n`.

## Main results

* `TauCeti.CycloCompletion.evalRoot_algHom_apply`, `TauCeti.CycloCompletion.taylorAt_algHom_apply`:
  naturality in the root algebra.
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

section RootAlgebra

section Eval

variable [Semiring B] [Semiring B'] [Algebra R B] [Algebra R B'] (hn : n ∈ S) {ζ : B}
  (hζ : aeval ζ (cyclotomic n R) = 0) (g : B →ₐ[R] B')

/-- An `R`-algebra map `g` of root algebras carries evaluation at `ζ` to evaluation at `g ζ`. -/
theorem evalRoot_algHom_apply (x : CycloCompletion R S) :
    evalRoot hn (g ζ) (by rw [aeval_algHom_apply, hζ, map_zero]) x = g (evalRoot hn ζ hζ x) := by
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective
    (proj (⟨cyclotomic n R, cyclotomic_mem_cycloIndex hn⟩ : cycloIndex R S) x)
  rw [evalRoot_eq_aeval_of_proj_eq_mk hn _ _ dvd_rfl hp.symm,
    evalRoot_eq_aeval_of_proj_eq_mk hn _ _ dvd_rfl hp.symm, aeval_algHom_apply]

end Eval

section Taylor

variable [CommRing B] [CommRing B'] [Algebra R B] [Algebra R B'] (hn : n ∈ S) {ζ : B}
  (hζ : aeval ζ (cyclotomic n R) = 0)

/-- An `R`-algebra map `g` of root algebras carries the Taylor expansion at `ζ` to the expansion
at `g ζ`, applying `g` to every coefficient. -/
theorem taylorAt_algHom_apply (g : B →ₐ[R] B') (x : CycloCompletion R S) :
    taylorAt hn (g ζ) (by rw [aeval_algHom_apply, hζ, map_zero]) x =
      PowerSeries.map (g : B →+* B') (taylorAt hn ζ hζ x) := by
  ext k
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective
    (proj (⟨cyclotomic n R ^ (k + 1), cyclotomic_pow_mem_cycloIndex hn (k + 1)⟩ : cycloIndex R S) x)
  rw [PowerSeries.coeff_map, coeff_taylorAt_of_proj_eq_mk hn _ _ dvd_rfl hp.symm,
    coeff_taylorAt_of_proj_eq_mk hn _ _ dvd_rfl hp.symm, AlgHom.coe_toRingHom, aeval_algHom_apply]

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

/-- The residue modulo `Φ_n ^ k` of the coefficient change of `x` is the image of a residue of
`x`. -/
private theorem proj_cyclotomic_pow_map_algebraMap {k : ℕ} {x : CycloCompletion R S} {p : R[X]}
    (hp : proj (⟨cyclotomic n R ^ k, cyclotomic_pow_mem_cycloIndex hn k⟩ : cycloIndex R S) x =
      AdjoinRoot.mk (cyclotomic n R ^ k) p) :
    proj (⟨cyclotomic n R' ^ k, cyclotomic_pow_mem_cycloIndex hn k⟩ : cycloIndex R' S)
        (map (algebraMap R R') S x) =
      AdjoinRoot.mk (cyclotomic n R' ^ k) (p.map (algebraMap R R')) := by
  rw [proj_map (algebraMap R R') (f := ⟨cyclotomic n R ^ k, cyclotomic_pow_mem_cycloIndex hn k⟩)
    (by rw [Polynomial.map_pow, map_cyclotomic]), hp, AdjoinRoot.map_mk]

variable [Semiring B] [Algebra R' B] [Algebra R B] [IsScalarTower R R' B] {ζ : B}
  (hζ : aeval ζ (cyclotomic n R') = 0)

/-- Evaluation commutes with coefficient change: evaluating the image of `x` in `R'[q]^S` at `ζ` is
evaluating `x` at `ζ`. -/
@[simp]
theorem evalRoot_map_algebraMap (x : CycloCompletion R S) :
    evalRoot hn ζ hζ (map (algebraMap R R') S x) =
      evalRoot hn ζ (by rwa [← map_cyclotomic n (algebraMap R R'), aeval_map_algebraMap] at hζ)
        x := by
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective
    (proj (⟨cyclotomic n R ^ 1, cyclotomic_pow_mem_cycloIndex hn 1⟩ : cycloIndex R S) x)
  rw [evalRoot_eq_aeval_of_proj_eq_mk hn ζ _ (dvd_pow_self _ one_ne_zero)
      (proj_cyclotomic_pow_map_algebraMap hn hp.symm),
    evalRoot_eq_aeval_of_proj_eq_mk hn ζ _ (dvd_pow_self _ one_ne_zero) hp.symm,
    aeval_map_algebraMap]

end Coefficients

section CoefficientsTaylor

variable {R' : Type*} [CommRing R'] [Algebra R R'] [CommRing B] [Algebra R' B] [Algebra R B]
  [IsScalarTower R R' B] (hn : n ∈ S) {ζ : B} (hζ : aeval ζ (cyclotomic n R') = 0)

/-- The Taylor expansion commutes with coefficient change: expanding the image of `x` in
`R'[q]^S` at `ζ` is expanding `x` at `ζ`. -/
@[simp]
theorem taylorAt_map_algebraMap (x : CycloCompletion R S) :
    taylorAt hn ζ hζ (map (algebraMap R R') S x) =
      taylorAt hn ζ (by rwa [← map_cyclotomic n (algebraMap R R'), aeval_map_algebraMap] at hζ)
        x := by
  ext k
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective
    (proj (⟨cyclotomic n R ^ (k + 1), cyclotomic_pow_mem_cycloIndex hn (k + 1)⟩ : cycloIndex R S) x)
  rw [coeff_taylorAt_of_proj_eq_mk hn ζ hζ dvd_rfl (proj_cyclotomic_pow_map_algebraMap hn hp.symm),
    coeff_taylorAt_of_proj_eq_mk hn ζ _ dvd_rfl hp.symm, hasseDeriv_map, aeval_map_algebraMap]

end CoefficientsTaylor

section Orders

variable {T : Set ℕ} (hTS : T ⊆ S) (hn : n ∈ T)

section Eval

variable [Semiring B] [Algebra R B] {ζ : B} (hζ : aeval ζ (cyclotomic n R) = 0)

/-- Restriction to a smaller set of orders containing `n` does not change the value at a root of
`Φ_n`. -/
@[simp]
theorem evalRoot_restrict (x : CycloCompletion R S) :
    evalRoot hn ζ hζ (restrict R hTS x) = evalRoot (hTS hn) ζ hζ x := by
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective
    (proj (⟨cyclotomic n R, cyclotomic_mem_cycloIndex (hTS hn)⟩ : cycloIndex R S) x)
  rw [evalRoot_eq_aeval_of_proj_eq_mk (hTS hn) ζ hζ dvd_rfl hp.symm,
    evalRoot_eq_aeval_of_proj_eq_mk hn ζ hζ (f := ⟨cyclotomic n R, cyclotomic_mem_cycloIndex hn⟩)
      dvd_rfl (by rw [proj_restrict]; exact hp.symm)]

end Eval

variable [CommRing B] [Algebra R B] {ζ : B} (hζ : aeval ζ (cyclotomic n R) = 0)

/-- Restriction to a smaller set of orders containing `n` does not change the Taylor expansion at
a root of `Φ_n`. -/
@[simp]
theorem taylorAt_restrict (x : CycloCompletion R S) :
    taylorAt hn ζ hζ (restrict R hTS x) = taylorAt (hTS hn) ζ hζ x := by
  ext k
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (proj
    (⟨cyclotomic n R ^ (k + 1), cyclotomic_pow_mem_cycloIndex (hTS hn) (k + 1)⟩ : cycloIndex R S) x)
  rw [coeff_taylorAt_of_proj_eq_mk (hTS hn) ζ hζ dvd_rfl hp.symm,
    coeff_taylorAt_of_proj_eq_mk hn ζ hζ
      (f := ⟨cyclotomic n R ^ (k + 1), cyclotomic_pow_mem_cycloIndex hn (k + 1)⟩) dvd_rfl
      (by rw [proj_restrict]; exact hp.symm)]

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
