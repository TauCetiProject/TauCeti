/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.AdicLift
public import TauCeti.RingTheory.WittVector.ModP.Basic
public import TauCeti.RingTheory.WittVector.Truncated.Teichmuller

import TauCeti.RingTheory.WittVector.Teichmuller.Congruence

/-!
# The residue coefficient map to Witt vectors modulo `p`

Let `R` be a commutative ring. Teichmüller representatives are not additive, and the class of `[a]`
modulo `p` depends on `a` and not only on `a` modulo `p`. Their `p`-th powers behave better: the
map `a ↦ [a] ^ p` induces a ring homomorphism `R / p → W(R) / p`, for every prime `p`.

If `k` is a perfect ring of characteristic `p` and `R / p` is a `k`-algebra, composing this
homomorphism with the inverse of the Frobenius of `k` gives ring homomorphisms
`ρ_n : k → W_n(R) / p`. Explicitly `ρ_n(x) = [a] ^ p` for every `a : R` whose class is the image of
`x ^ (1 / p)`. They make `W_n(R) / p` a `k`-algebra, lift the structure map `k → R / p` through the
zeroth coordinate, and satisfy `R ρ_(n+1) = ρ_n` and `F ρ_(n+1)(x) = ρ_n(x ^ p)`. For a ring
homomorphism `W(k) → R`, such as the coefficient map of a complete discrete valuation ring with
residue field `k`, this is the residue coefficient map of Hesselholt and Madsen.

## Main definitions

* `WittVector.teichmullerPowModP`: the ring homomorphism `R / p → W(R) / p`, `a ↦ [a] ^ p`.
* `TruncatedWittVector.residueCoeffHom`: the residue coefficient map `ρ_n : k → W_n(R) / p`.
* `TruncatedWittVector.residueCoeffAlgebra`: the resulting `k`-algebra structure on `W_n(R) / p`.
* `WittVector.residueAlgebra`: the `k`-algebra structure on `R / p` for a `W(k)`-algebra `R`.

## Main results

* `TruncatedWittVector.residueCoeffHom_pow`: `ρ_n(y ^ p) = [a] ^ p` when `a` lifts `y`.
* `TruncatedWittVector.map_truncate_residueCoeffHom`,
  `TruncatedWittVector.map_frobenius_residueCoeffHom`: compatibility with restriction and Frobenius.
* `TruncatedWittVector.constantCoeffModP_residueCoeffHom`: `ρ_(n+1)` lifts `k → R / p`.

## References

* L. Hesselholt and I. Madsen, *On the K-theory of local fields*, Ann. of Math. 158 (2003),
  §3.1.
-/

public section

noncomputable section

namespace WittVector

variable {p : ℕ} [hp : Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

local notation "𝕎" => WittVector p

/-- If `p` divides `a`, then the Teichmüller representative `[a]` is a Verschiebung modulo `p`. -/
theorem exists_verschiebungModP_eq_teichmuller {a : R} (ha : (p : R) ∣ a) :
    ∃ x, verschiebungModP x = (Ideal.Quotient.mk _ (teichmuller p a) : ModP (𝕎 R) p) := by
  obtain ⟨b, rfl⟩ := ha
  -- `[p b] - p [b]` has zeroth coordinate `0`, so it is a Verschiebung.
  have h : teichmuller p ((p : R) * b) - (p : 𝕎 R) * teichmuller p b =
      verschiebung (shift (teichmuller p ((p : R) * b) - (p : 𝕎 R) * teichmuller p b) 1) := by
    refine eq_iterate_verschiebung (n := 1) fun i hi ↦ ?_
    rw [Nat.lt_one_iff.mp hi, ← constantCoeff_apply, map_sub, map_mul _ (p : 𝕎 R), map_natCast,
      constantCoeff_apply, constantCoeff_apply, teichmuller_coeff_zero, teichmuller_coeff_zero,
      sub_self]
  refine ⟨Ideal.Quotient.mk _
    (shift (teichmuller p ((p : R) * b) - (p : 𝕎 R) * teichmuller p b) 1), ?_⟩
  rw [verschiebungModP_mk, ← h, Ideal.Quotient.mk_eq_mk_iff_sub_mem, sub_sub_cancel_left]
  exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))

variable (p R) in
/-- **The `p`-th power of the Teichmüller map modulo `p`**, as a ring homomorphism
`R / p → W(R) / p` sending the class of `a` to the class of `[a] ^ p`. -/
def teichmullerPowModP : ModP R p →+* ModP (𝕎 R) p :=
  Ideal.Quotient.lift _
    { toFun := fun a ↦ Ideal.Quotient.mk _ (teichmuller p a ^ p)
      map_one' := by simp
      map_zero' := by simp [hp.out.ne_zero]
      map_mul' := fun a b ↦ by simp [mul_pow]
      map_add' := fun a b ↦ by
        rw [← map_add, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]
        exact natCast_dvd_teichmuller_add_pow_sub a b }
    fun a ha ↦ by
      obtain ⟨x, hx⟩ := exists_verschiebungModP_eq_teichmuller (Ideal.mem_span_singleton.mp ha)
      rw [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_pow, ← hx]
      exact pow_eq_zero_of_le hp.out.two_le
        (by rw [sq, verschiebungModP_mul_verschiebungModP])

@[simp]
theorem teichmullerPowModP_mk (a : R) :
    teichmullerPowModP p R (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (teichmuller p a) ^ p := by
  rw [← map_pow]
  exact Ideal.Quotient.lift_mk ..

/-- `a ↦ [a] ^ p` is natural in the ring `R`. -/
theorem map_teichmullerPowModP (f : R →+* S) (x : ModP R p) :
    ModP.map p (map f) (teichmullerPowModP p R x) = teichmullerPowModP p S (ModP.map p f x) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp

section ResidueAlgebra

variable (R) (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p]

/-- For a perfect ring `k` of characteristic `p` and a `W(k)`-algebra `R`, the reduction `R / p` is
an algebra over `k = W(k) / p`. This is a definition and not an instance, because `R / p` may
already carry a `k`-algebra structure. -/
@[implicit_reducible]
def residueAlgebra [Algebra (WittVector p k) R] : Algebra k (ModP R p) :=
  (TauCeti.WittVector.residueHom (Ideal.mem_span_singleton_self (p : R))
    (algebraMap (WittVector p k) R)).toAlgebra

variable {k}

/-- The structure map of `WittVector.residueAlgebra` sends the zeroth coordinate of `z : W(k)` to
the class of the image of `z` in `R`. -/
theorem algebraMap_residueAlgebra_coeff_zero [Algebra (WittVector p k) R] (z : WittVector p k) :
    letI := residueAlgebra (p := p) R k
    algebraMap k (ModP R p) (z.coeff 0) =
      Ideal.Quotient.mk _ (algebraMap (WittVector p k) R z) :=
  RingHom.congr_fun (TauCeti.WittVector.residueHom_comp_constantCoeff
    (Ideal.mem_span_singleton_self (p : R)) (algebraMap (WittVector p k) R)) z

end ResidueAlgebra

end WittVector

namespace TruncatedWittVector

variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]
variable {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p] [Algebra k (ModP R p)]

variable (p R k) in
/-- **The residue coefficient map** `ρ_n : k → W_n(R) / p`, for a perfect ring `k` of characteristic
`p` and a `k`-algebra structure on `R / p`. It sends `x` to `[a] ^ p` for every `a : R` whose class
in `R / p` is the image of `x ^ (1 / p)`. -/
def residueCoeffHom (n : ℕ) : k →+* ModP (TruncatedWittVector p n R) p :=
  ((ModP.map p (WittVector.truncate n)).comp (WittVector.teichmullerPowModP p R)).comp
    ((algebraMap k (ModP R p)).comp (frobeniusEquiv k p).symm.toRingHom)

/-- **The residue coefficient map on representatives**: if `a : R` lifts the image of `y` in
`R / p`, then `ρ_n(y ^ p) = [a] ^ p`. -/
theorem residueCoeffHom_pow (n : ℕ) {y : k} {a : R}
    (ha : Ideal.Quotient.mk _ a = algebraMap k (ModP R p) y) :
    residueCoeffHom p R k n (y ^ p) = Ideal.Quotient.mk _ (teichmuller p n a) ^ p := by
  simp [residueCoeffHom, ← ha]

/-- Restriction carries `ρ_m` to `ρ_n`. -/
@[simp]
theorem map_truncate_residueCoeffHom {n m : ℕ} (h : n ≤ m) (x : k) :
    ModP.map p (truncate h) (residueCoeffHom p R k m x) = residueCoeffHom p R k n x := by
  obtain ⟨y, rfl⟩ := (frobeniusEquiv k p).surjective x
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (algebraMap k (ModP R p) y)
  rw [frobeniusEquiv_apply, frobenius_def, residueCoeffHom_pow m ha, residueCoeffHom_pow n ha,
    map_pow, ModP.map_mk, truncate_teichmuller]

/-- The Frobenius carries `ρ_(n+1)(x)` to `ρ_n(x ^ p)`. -/
@[simp]
theorem map_frobenius_residueCoeffHom (n : ℕ) (x : k) :
    ModP.map p (frobenius n) (residueCoeffHom p R k (n + 1) x) =
      residueCoeffHom p R k n (x ^ p) := by
  rw [map_frobenius_modP, map_truncate_residueCoeffHom, map_pow]

/-- The residue coefficient map lifts the structure map `k → R / p` through the zeroth
coordinate. -/
@[simp]
theorem constantCoeffModP_residueCoeffHom (n : ℕ) (x : k) :
    constantCoeffModP n (residueCoeffHom p R k (n + 1) x) = algebraMap k (ModP R p) x := by
  obtain ⟨y, rfl⟩ := (frobeniusEquiv k p).surjective x
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (algebraMap k (ModP R p) y)
  rw [frobeniusEquiv_apply, frobenius_def, residueCoeffHom_pow _ ha, map_pow, constantCoeffModP_mk,
    teichmuller_coeff, ite_eq_left (Fin.val_zero _), ha, map_pow]

/-- The residue coefficient map is natural in `R`. -/
theorem map_residueCoeffHom [Algebra k (ModP S p)] (n : ℕ) (f : R →+* S)
    (hf : (ModP.map p f).comp (algebraMap k (ModP R p)) = algebraMap k (ModP S p)) (x : k) :
    ModP.map p (map n f) (residueCoeffHom p R k n x) = residueCoeffHom p S k n x := by
  obtain ⟨y, rfl⟩ := (frobeniusEquiv k p).surjective x
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (algebraMap k (ModP R p) y)
  have ha' : Ideal.Quotient.mk _ (f a) = algebraMap k (ModP S p) y := by
    rw [← hf, RingHom.comp_apply, ← ha, ModP.map_mk]
  rw [frobeniusEquiv_apply, frobenius_def, residueCoeffHom_pow n ha, residueCoeffHom_pow n ha',
    map_pow, ModP.map_mk, map_teichmuller]

/-- Scalars pass through the Verschiebung by the Frobenius: `ρ_(n+1)(x) V(a) = V(ρ_n(x ^ p) a)`. -/
theorem residueCoeffHom_mul_verschiebungModP (n : ℕ) (x : k)
    (a : ModP (TruncatedWittVector p n R) p) :
    residueCoeffHom p R k (n + 1) x * verschiebungModP n a =
      verschiebungModP n (residueCoeffHom p R k n (x ^ p) * a) := by
  rw [mul_verschiebungModP, map_frobenius_residueCoeffHom]

variable (p R k) in
/-- The `k`-algebra structure on `W_n(R) / p` given by the residue coefficient map `ρ_n`. It is a
definition and not an instance, because the structure map is not the obvious one: it sends `x` to
`[a] ^ p` for a lift `a` of `x ^ (1 / p)`, not to the class of a Teichmüller representative. -/
@[implicit_reducible]
def residueCoeffAlgebra (n : ℕ) : Algebra k (ModP (TruncatedWittVector p n R) p) :=
  (residueCoeffHom p R k n).toAlgebra

/-- The structure map of `TruncatedWittVector.residueCoeffAlgebra` is the residue coefficient
map. -/
theorem algebraMap_residueCoeffAlgebra (n : ℕ) :
    letI := residueCoeffAlgebra p R k n
    algebraMap k (ModP (TruncatedWittVector p n R) p) = residueCoeffHom p R k n :=
  (rfl)

/-- **The residue coefficient map of a `W(k)`-algebra** `R`: if `z : W(k)` has zeroth coordinate
`y`, then `ρ_n(y ^ p) = [f(z)] ^ p`, where `f : W(k) → R` is the structure map. In particular the
right-hand side only depends on `y`. -/
theorem residueCoeffHom_residueAlgebra_pow (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p]
    [Algebra (WittVector p k) R] (n : ℕ) (z : WittVector p k) :
    letI := WittVector.residueAlgebra (p := p) R k
    residueCoeffHom p R k n (z.coeff 0 ^ p) =
      Ideal.Quotient.mk _ (teichmuller p n (algebraMap (WittVector p k) R z)) ^ p :=
  letI := WittVector.residueAlgebra (p := p) R k
  residueCoeffHom_pow n (WittVector.algebraMap_residueAlgebra_coeff_zero R z).symm

end TruncatedWittVector
