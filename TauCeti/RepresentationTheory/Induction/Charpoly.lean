/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Data.ZMod.QuotientGroup
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.LeftCoset
public import TauCeti.RepresentationTheory.Charpoly
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.Charpoly.Degree
import TauCeti.LinearAlgebra.Charpoly.Orbits

/-!
# Characteristic polynomials of induced representations

For a finite-index subgroup `H ≤ G`, each orbit of `g` on `G ⧸ H` contributes one
factor to the characteristic polynomial of the induced action. If the orbit of `xH`
has length `d`, its factor is the polynomial of `x⁻¹ * g ^ d * x` acting on the
original representation, evaluated at `X ^ d`. For geometric Frobenius this is the
substitution by the residue degree in the unramified induction formula.

The computation uses the coset coordinates of `Representation.coindVEquivPi`. The
orbit indexing and return elements follow Mathlib's transfer formula
`MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot`. The version with a given
enumeration of the cycles allows the index set to come from the application.

For coinduction the finite-index hypothesis is not assumed: the coinduced module is required to be
finite free so that its characteristic polynomial is defined, and this forces finite index unless
`V = 0` (`Representation.finiteIndex_of_moduleFinite_coindV`).

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), (1.2.5)(i).
* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*, Invent. Math.
  221 (2020), §2.5, proof of Lemma 2.10.
-/

public section

open Polynomial MulAction Subgroup QuotientGroup TauCeti.Rep

namespace Representation

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
  {H : Subgroup G} (ρ : Representation R H V) (g : G)

variable [Module.Free R V] [Module.Finite R V]

private theorem charpoly_rightCosetFactor_of_return (q : G ⧸ H) (x : G) (hx : ↑x = q)
    (r : H) (hr : g * x = x * r) :
    (ρ (rightCosetFactor (((quotientRightRelEquivQuotientLeftRel H).symm q).out * g))).charpoly =
      (ρ r).charpoly := by
  -- The right-coset coordinate uses t, whereas the specified left coset uses x.
  -- Their product in H conjugates the two return elements.
  let t := ((quotientRightRelEquivQuotientLeftRel H).symm q).out
  have ht : ((t⁻¹ : G) : G ⧸ H) = q :=
    mk_inv_out_quotientRightRelEquivQuotientLeftRel_symm _
  let s : H := ⟨t * x, by simpa using QuotientGroup.eq.mp (ht.trans hx.symm)⟩
  have he : t * g = (s * r * s⁻¹ : H) * t := by
    simp only [s, Subgroup.coe_mul, Subgroup.coe_inv]
    rw [mul_assoc t x, ← hr]
    group
  rw [he, rightCosetFactor_mul, rightCosetFactor_out, mul_one, charpoly_apply_conj]

section Coinduction

variable [Module.Free R (coindV H.subtype ρ)] [Module.Finite R (coindV H.subtype ρ)]

/-- **Characteristic polynomial of coinduction with specified cycles.** The equivalence
`e` enumerates the cosets by cycles of lengths `d i`, starting at `x i`. The return
equation `g ^ d i * x i = x i * r i` identifies the subgroup element acting after one cycle. -/
theorem charpoly_coind_apply_of_equiv {ι : Type*} [Fintype ι] {d : ι → ℕ} [∀ i, NeZero (d i)]
    (e : (Σ i, ZMod (d i)) ≃ G ⧸ H) (x : ι → G)
    (he : ∀ i (j : ℤ), e ⟨i, j⟩ = g ^ j • (x i : G ⧸ H))
    (r : ι → H) (hr : ∀ i, g ^ d i * x i = x i * r i) :
    (coind H.subtype ρ g).charpoly = ∏ i, expand R (d i) (ρ (r i)).charpoly := by
  let E : coindV H.subtype ρ ≃ₗ[R] (∀ i, ZMod (d i) → V) :=
    ((coindVEquivPi H ρ).trans (LinearEquiv.funCongrLeft R V e)).trans
      (LinearEquiv.piCurry R fun i (_ : ZMod (d i)) ↦ V)
  have hE (u : coindV H.subtype ρ) (i : ι) (j : ZMod (d i)) :
      E u i j = coindVEquivPi H ρ u (e ⟨i, j⟩) := by
    simp [E, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Sigma.curry]
  have hcoord (k : G) (u : ∀ i, ZMod (d i) → V) (i : ι) (j l : ZMod (d i))
      (hk : k⁻¹ • e ⟨i, j⟩ = e ⟨i, l⟩) :
      E.conj (coind H.subtype ρ k) u i j =
        ρ (rightCosetFactor (((quotientRightRelEquivQuotientLeftRel H).symm
          (e ⟨i, j⟩)).out * k)) (u i l) := by
    rw [LinearEquiv.conj_apply_apply, hE, coindVEquivPi_apply_coind, hk]
    rw [← hE, E.apply_symm_apply]
  have hs (i : ι) (j : ZMod (d i)) : g⁻¹ • e ⟨i, j + 1⟩ = e ⟨i, j⟩ := by
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective j
    rw [← Int.cast_one (R := ZMod (d i)), ← Int.cast_add, add_comm m 1]
    simp only [he, zpow_add, zpow_one, mul_smul, inv_smul_smul]
  have h0 (i : ι) : e ⟨i, 0⟩ = (x i : G ⧸ H) := by simpa using he i 0
  have hfix (i : ι) : (g ^ d i)⁻¹ • e ⟨i, 0⟩ = e ⟨i, 0⟩ := by
    rw [inv_smul_eq_iff, h0]
    simpa [h0] using he i (d i)
  -- Compute the return by translating once by the full power, avoiding a product
  -- of the intermediate coset corrections.
  let B (i : ι) := ρ (rightCosetFactor
    (((quotientRightRelEquivQuotientLeftRel H).symm (e ⟨i, 0⟩)).out * g ^ d i))
  rw [← E.charpoly_conj]
  refine (LinearMap.charpoly_eq_prod_expand_of_cyclic _ ?_ (fun _ ↦ 0) B ?_).trans ?_
  · intro u i j hu
    rw [hcoord g u i _ _ (hs i j), hu, map_zero]
  · intro u i
    rw [← LinearEquiv.conj_pow, ← map_pow]
    exact hcoord _ u i _ _ (hfix i)
  · refine Fintype.prod_congr _ _ fun i ↦ congrArg (expand R (d i)) ?_
    exact charpoly_rightCosetFactor_of_return ρ _ _ (x i) (h0 i).symm _ (hr i)

/-- The characteristic polynomial of a coinduced action is the product over coset
orbits of the polynomials of the conjugated return powers, with orbit-length substitution.
The instance arguments on the coinduced module hold when `H` has finite index
(`Representation.free_coindV`, `Representation.moduleFinite_coindV`), and force this unless `V = 0`
(`Representation.finiteIndex_of_moduleFinite_coindV`). -/
theorem charpoly_coind_apply
    [Fintype (orbitRel.Quotient (zpowers g) (G ⧸ H))] :
    (coind H.subtype ρ g).charpoly =
      ∏ q : orbitRel.Quotient (zpowers g) (G ⧸ H),
        expand R (Function.minimalPeriod (g • ·) q.out)
          (ρ ⟨q.out.out⁻¹ * g ^ Function.minimalPeriod (g • ·) q.out * q.out.out,
            out_conj_pow_minimalPeriod_mem H g q.out⟩).charpoly := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · simp [LinearMap.charpoly_eq_one_of_subsingleton]
  have := finiteIndex_of_moduleFinite_coindV H ρ
  refine charpoly_coind_apply_of_equiv ρ g (H.quotientEquivSigmaZMod g).symm
    (fun q ↦ q.out.out) ?_ _ ?_
  · intro q j
    rw [QuotientGroup.out_eq', Equiv.symm_apply_eq, quotientEquivSigmaZMod_apply]
  · intro q
    simp [mul_assoc]

end Coinduction

/-- In the tensor model of induction, each specified coset cycle contributes the
characteristic polynomial of its return element with `X ^ (d i)` substituted for `X`. -/
theorem charpoly_ind_apply_of_equiv [Module.Free R (IndV H.subtype ρ)]
    [Module.Finite R (IndV H.subtype ρ)] {ι : Type*} [Fintype ι] {d : ι → ℕ}
    [∀ i, NeZero (d i)] (e : (Σ i, ZMod (d i)) ≃ G ⧸ H) (x : ι → G)
    (he : ∀ i (j : ℤ), e ⟨i, j⟩ = g ^ j • (x i : G ⧸ H))
    (r : ι → H) (hr : ∀ i, g ^ d i * x i = x i * r i) :
    (ind H.subtype ρ g).charpoly = ∏ i, expand R (d i) (ρ (r i)).charpoly := by
  classical
  have : Finite (G ⧸ H) := Finite.of_equiv _ e
  have : H.FiniteIndex := finiteIndex_of_finite_quotient
  have := Module.Free.of_equiv (indCoindEquiv ρ).toLinearEquiv
  have := Module.Finite.equiv (indCoindEquiv ρ).toLinearEquiv
  rw [(indCoindEquiv ρ).charpoly_apply_eq]
  exact charpoly_coind_apply_of_equiv ρ g e x he r hr

/-- The same orbit product for the tensor model of induction from a finite-index subgroup. -/
theorem charpoly_ind_apply [H.FiniteIndex] [Module.Free R (IndV H.subtype ρ)]
    [Fintype (orbitRel.Quotient (zpowers g) (G ⧸ H))] :
    (ind H.subtype ρ g).charpoly =
      ∏ q : orbitRel.Quotient (zpowers g) (G ⧸ H),
        expand R (Function.minimalPeriod (g • ·) q.out)
          (ρ ⟨q.out.out⁻¹ * g ^ Function.minimalPeriod (g • ·) q.out * q.out.out,
            out_conj_pow_minimalPeriod_mem H g q.out⟩).charpoly := by
  classical
  have := Module.Free.of_equiv (indCoindEquiv ρ).toLinearEquiv
  have := Module.Finite.equiv (indCoindEquiv ρ).toLinearEquiv
  rw [(indCoindEquiv ρ).charpoly_apply_eq, charpoly_coind_apply]

end Representation
