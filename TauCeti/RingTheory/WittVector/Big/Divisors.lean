/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Big.RestrictionKernel
public import TauCeti.RingTheory.WittVector.Big.Teichmuller

import TauCeti.Data.Nat.GCD
import TauCeti.RingTheory.WittVector.Big.Identities

/-!
# Frobenius and Verschiebung between the big Witt rings of divisor sets

For `m ≥ 1` let `W_m(R)` be the big Witt ring `W_{Div(m)}(R)` of the truncation set of divisors
of `m`. If `d` divides `m`, then `Div(m) / (m / d) = Div(d)`, so the Frobenius and the Verschiebung
of index `m / d` are maps `F_{m/d} : W_m(R) → W_d(R)` and `V_{m/d} : W_d(R) → W_m(R)`. This file
defines them with these sources and targets, indexed by the divisibility `d ∣ m ≠ 0`, and restates
their relations. In this form the composition laws and the interchange formula need no
identification of truncation sets. The ghost components are indexed in the same way, as
`w_{m/d} : W_m(R) → R`.

## Main definitions

* `TauCeti.BigWittVector.divisorsFrobenius h`, `TauCeti.BigWittVector.divisorsVerschiebung h`: the
  maps `F_{m/d}` and `V_{m/d}`, for `h : d ∈ divisors m`.
* `TauCeti.BigWittVector.divisorsGhostComponent h`: the ghost component `w_{m/d}`, for
  `h : d ∈ divisors m`.
* `TauCeti.BigWittVector.divisorsOneEquiv R`: the isomorphism `W_1(R) ≃ R`.

## Main results

* `TauCeti.BigWittVector.divisorsFrobenius_divisorsVerschiebung`: `F_{m/d} V_{m/d} = m / d`.
* `TauCeti.BigWittVector.divisorsVerschiebung_divisorsFrobenius_mul`: the projection formula.
* `TauCeti.BigWittVector.divisorsFrobenius_divisorsVerschiebung_gcd`: for divisors `d` and `k` of
  `m` with greatest common divisor `g`, `F_{m/k} V_{m/d} = (m / lcm(d, k)) V_{k/g} F_{d/g}`.
* `TauCeti.BigWittVector.divisorsGhostComponent_divisorsFrobenius`,
  `TauCeti.BigWittVector.divisorsGhostComponent_divisorsVerschiebung`: `w_{d/e} F_{m/d} = w_{m/e}`
  and `w_{m/d} V_{m/c} = (m / c) w_{c/d}`.

## References

* L. Hesselholt, *The big de Rham–Witt complex*, Acta Math. 214 (2015), §1, Lemma 1.5.
* F. Wagner, *q-Witt vectors and q-Hodge complexes*, arXiv:2410.23078v5, §2.1–2.2.
-/

public section

noncomputable section

namespace TauCeti.BigWittVector

open BigWitt TruncationSet

variable {S T : TruncationSet} {c d e k m : ℕ} {R R' : Type*} [CommRing R] [CommRing R']

/-- The Frobenius `F_{m/d} : W_m(R) → W_d(R)` for a divisor `d` of `m ≠ 0`. -/
def divisorsFrobenius (h : d ∈ divisors m) :
    BigWittVector (divisors m) R →+* BigWittVector (divisors d) R :=
  (restrict (divisors_div_div h).ge).comp (frobenius (m / d))

/-- The Verschiebung `V_{m/d} : W_d(R) → W_m(R)` for a divisor `d` of `m ≠ 0`. -/
def divisorsVerschiebung (h : d ∈ divisors m) :
    BigWittVector (divisors d) R →+ BigWittVector (divisors m) R :=
  (verschiebung (m / d)).comp (restrict (divisors_div_div h).le : _ →+* _).toAddMonoidHom

theorem divisorsFrobenius_apply (h : d ∈ divisors m) (x : BigWittVector (divisors m) R) :
    divisorsFrobenius h x = restrict (divisors_div_div h).ge (frobenius (m / d) x) :=
  (rfl)

theorem divisorsVerschiebung_apply (h : d ∈ divisors m) (x : BigWittVector (divisors d) R) :
    divisorsVerschiebung h x = verschiebung (m / d) (restrict (divisors_div_div h).le x) :=
  (rfl)

/-- The coordinates of `V_{m/d} x` are those of `x` at the multiples of `m / d`, and zero
elsewhere. -/
theorem coeff_divisorsVerschiebung (h : d ∈ divisors m) (x : BigWittVector (divisors d) R)
    (n : ℕ) :
    (divisorsVerschiebung h x).coeff n = if m / d ∣ n then x.coeff (n / (m / d)) else 0 := by
  have hx : (divisors d : Set ℕ).indicator x.coeff = x.coeff :=
    Set.indicator_eq_self.2 (Function.support_subset_iff'.2 x.coeff_eq_zero_of_notMem)
  rw [divisorsVerschiebung_apply, coeff_verschiebung, coeff_restrict, divisors_div_div h, hx]

/-- The coordinate of `V_{m/d} x` of index `m / d` is the first coordinate of `x`. -/
@[simp]
theorem coeff_div_divisorsVerschiebung (h : d ∈ divisors m) (x : BigWittVector (divisors d) R) :
    (divisorsVerschiebung h x).coeff (m / d) = x.coeff 1 := by
  rw [coeff_divisorsVerschiebung, ite_eq_left dvd_rfl, Nat.div_self (div_pos_of_mem_divisors h)]

/-- The Frobenius depends only on the numerical value of its index. This replaces the index under a
restriction map, where rewriting is not possible because the source of the restriction map depends
on the index. -/
theorem restrict_frobenius_congr {n n' : ℕ} (hn : n = n') (h : T ≤ S / n)
    (h' : T ≤ S / n') (x : BigWittVector S R) :
    restrict h (frobenius n x) = restrict h' (frobenius n' x) := by
  subst hn; rfl

-- The Verschiebung depends only on the numerical value of its index.
private theorem verschiebung_restrict_congr {n n' : ℕ} (hn : n = n') (h : S / n ≤ T)
    (h' : S / n' ≤ T) (x : BigWittVector T R) :
    verschiebung n (restrict h x) = verschiebung n' (restrict h' x) := by
  subst hn; rfl

private theorem verschiebung_restrict_frobenius_congr {n n' l l' : ℕ} (hn : n = n') (hl : l = l')
    (h : T / n ≤ S / l) (h' : T / n' ≤ S / l') (x : BigWittVector S R) :
    verschiebung n (restrict h (frobenius l x)) =
      verschiebung n' (restrict h' (frobenius l' x)) := by
  subst hn hl; rfl

/-- `F_1` is the identity. -/
@[simp]
theorem divisorsFrobenius_self (h : m ∈ divisors m) (x : BigWittVector (divisors m) R) :
    divisorsFrobenius h x = x := by
  have h1 : divisors m ≤ divisors m / 1 := (div_one _).ge
  rw [divisorsFrobenius_apply, restrict_frobenius_congr (Nat.div_self (pos_of_mem h)) _ h1,
    frobenius_one, restrict_restrict, restrict_self, RingHom.id_apply]

/-- `V_1` is the identity. -/
@[simp]
theorem divisorsVerschiebung_self (h : m ∈ divisors m) (x : BigWittVector (divisors m) R) :
    divisorsVerschiebung h x = x := by
  have h1 : divisors m / 1 ≤ divisors m := (div_one _).le
  rw [divisorsVerschiebung_apply, verschiebung_restrict_congr (Nat.div_self (pos_of_mem h)) _ h1,
    verschiebung_one, restrict_restrict, restrict_self, RingHom.id_apply]

/-- `F_{d/e} F_{m/d} = F_{m/e}` for `e ∣ d ∣ m`. -/
@[simp]
theorem divisorsFrobenius_divisorsFrobenius (he : e ∈ divisors d) (hd : d ∈ divisors m)
    (x : BigWittVector (divisors m) R) :
    divisorsFrobenius he (divisorsFrobenius hd x) =
      divisorsFrobenius (mem_divisors_trans he hd) x := by
  simp only [divisorsFrobenius_apply, frobenius_restrict, frobenius_frobenius, restrict_restrict]
  exact restrict_frobenius_congr
    (Nat.div_mul_div (mem_divisors.1 hd).1 (mem_divisors.1 he).1) _ _ x

/-- `V_{m/d} V_{d/e} = V_{m/e}` for `e ∣ d ∣ m`. -/
@[simp]
theorem divisorsVerschiebung_divisorsVerschiebung (he : e ∈ divisors d) (hd : d ∈ divisors m)
    (x : BigWittVector (divisors e) R) :
    divisorsVerschiebung hd (divisorsVerschiebung he x) =
      divisorsVerschiebung (mem_divisors_trans he hd) x := by
  simp only [divisorsVerschiebung_apply, restrict_verschiebung, verschiebung_verschiebung,
    restrict_restrict]
  exact verschiebung_restrict_congr
    (Nat.div_mul_div (mem_divisors.1 hd).1 (mem_divisors.1 he).1) _ _ x

/-- `F_{m/d} V_{m/d} = m / d`. -/
@[simp]
theorem divisorsFrobenius_divisorsVerschiebung (h : d ∈ divisors m)
    (x : BigWittVector (divisors d) R) :
    divisorsFrobenius h (divisorsVerschiebung h x) = (m / d : ℕ) * x := by
  rw [divisorsFrobenius_apply, divisorsVerschiebung_apply, frobenius_verschiebung, map_mul,
    map_natCast, restrict_restrict, restrict_self, RingHom.id_apply]

/-- **The projection formula** `V_{m/d}(F_{m/d}(x) y) = x V_{m/d}(y)`. -/
theorem divisorsVerschiebung_divisorsFrobenius_mul (h : d ∈ divisors m)
    (x : BigWittVector (divisors m) R) (y : BigWittVector (divisors d) R) :
    divisorsVerschiebung h (divisorsFrobenius h x * y) = x * divisorsVerschiebung h y := by
  rw [divisorsFrobenius_apply, divisorsVerschiebung_apply, divisorsVerschiebung_apply, map_mul,
    restrict_restrict, restrict_self, RingHom.id_apply, verschiebung_frobenius_mul]

/-- **Interchange of Frobenius and Verschiebung.** For divisors `d` and `k` of `m` with greatest
common divisor `g`, `F_{m/k} V_{m/d} = (m / lcm(d, k)) V_{k/g} F_{d/g}` as maps
`W_d(R) → W_k(R)`. -/
theorem divisorsFrobenius_divisorsVerschiebung_gcd (hd : d ∈ divisors m) (hk : k ∈ divisors m)
    (x : BigWittVector (divisors d) R) :
    divisorsFrobenius hk (divisorsVerschiebung hd x) =
      (m / d.lcm k : ℕ) * divisorsVerschiebung (gcd_mem_divisors_right d hk)
        (divisorsFrobenius (gcd_mem_divisors_left hd k) x) := by
  obtain ⟨hdm, hm⟩ := mem_divisors.1 hd
  have hkm := (mem_divisors.1 hk).1
  have hc : (m / k).gcd (m / d) = m / d.lcm k := by rw [Nat.gcd_div_div hkm hdm, Nat.lcm_comm]
  have hpos : 0 < m / d.lcm k := Nat.div_pos
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.lcm_dvd hdm hkm))
    (Nat.lcm_pos (pos_of_mem hd) (pos_of_mem hk))
  have hV : m / d / (m / k).gcd (m / d) = k / d.gcd k := by
    rw [hc, Nat.div_eq_of_eq_mul_left hpos (Nat.div_gcd_mul_div_lcm hdm hkm).symm]
  have hF : m / k / (m / k).gcd (m / d) = d / d.gcd k := by
    rw [hc, Nat.lcm_comm, Nat.gcd_comm]
    exact Nat.div_eq_of_eq_mul_left (Nat.lcm_comm d k ▸ hpos)
      (Nat.div_gcd_mul_div_lcm hkm hdm).symm
  simp only [divisorsFrobenius_apply, divisorsVerschiebung_apply, frobenius_verschiebung_gcd,
    map_mul, map_natCast, restrict_verschiebung, frobenius_restrict, restrict_restrict]
  exact congrArg₂ (· * ·) (congrArg _ hc) (verschiebung_restrict_frobenius_congr hV hF _ _ x)

/-- The Frobenius maps commute with coefficient homomorphisms. -/
@[simp]
theorem divisorsFrobenius_map (h : d ∈ divisors m) (f : R →+* R')
    (x : BigWittVector (divisors m) R) :
    divisorsFrobenius h (map f x) = map f (divisorsFrobenius h x) := by
  rw [divisorsFrobenius_apply, frobenius_map, ← map_restrict, divisorsFrobenius_apply]

/-- The Verschiebung maps commute with coefficient homomorphisms. -/
@[simp]
theorem divisorsVerschiebung_map (h : d ∈ divisors m) (f : R →+* R')
    (x : BigWittVector (divisors d) R) :
    divisorsVerschiebung h (map f x) = map f (divisorsVerschiebung h x) := by
  rw [divisorsVerschiebung_apply, ← map_restrict, verschiebung_map, divisorsVerschiebung_apply]

/-- `F_{m/d}(τ_m(r)) = τ_d(r ^ (m / d))`. -/
@[simp]
theorem divisorsFrobenius_teichmuller (h : d ∈ divisors m) (r : R) :
    divisorsFrobenius h (teichmuller (divisors m) r) = teichmuller (divisors d) (r ^ (m / d)) := by
  rw [divisorsFrobenius_apply, frobenius_teichmuller, restrict_teichmuller]

/-- For a divisor `d` of `m ≠ 0`, the ideal `V_{m/d} W_d(R)` of `W_m(R)` consists of the values of
`V_{m/d} : W_d(R) → W_m(R)`. -/
theorem mem_verschiebungIdeal_div_iff (h : d ∈ divisors m) {x : BigWittVector (divisors m) R} :
    x ∈ verschiebungIdeal (divisors m) R (m / d) ↔ ∃ y, divisorsVerschiebung h y = x := by
  rw [mem_verschiebungIdeal]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨restrict (divisors_div_div h).ge y, ?_⟩, fun ⟨y, hy⟩ ↦
    ⟨_, (divisorsVerschiebung_apply h y).symm.trans hy⟩⟩
  rw [divisorsVerschiebung_apply, restrict_restrict, restrict_self, RingHom.id_apply, hy]

/-! ### Ghost components -/

/-- The ghost component `w_{m/d} : W_m(R) → R` for a divisor `d` of `m ≠ 0`. With this indexing
`w_{d/e} F_{m/d} = w_{m/e}` for `e ∣ d ∣ m`. -/
def divisorsGhostComponent (h : d ∈ divisors m) : BigWittVector (divisors m) R →+* R :=
  (Pi.evalRingHom _ ⟨m / d, div_mem_divisors h⟩).comp ghostMap

/-- `w_{m/d}` is the component of the ghost map at the index `m / d`. -/
theorem divisorsGhostComponent_eq_ghostMap (h : d ∈ divisors m)
    (x : BigWittVector (divisors m) R) :
    divisorsGhostComponent h x = ghostMap x ⟨m / d, div_mem_divisors h⟩ :=
  (rfl)

theorem divisorsGhostComponent_apply (h : d ∈ divisors m) (x : BigWittVector (divisors m) R) :
    divisorsGhostComponent h x = ghostPolynomial (m / d) x.coeff := by
  rw [divisorsGhostComponent_eq_ghostMap, ghostMap_apply]

/-- The first ghost component is the first coordinate. -/
@[simp]
theorem divisorsGhostComponent_self (h : m ∈ divisors m) (x : BigWittVector (divisors m) R) :
    divisorsGhostComponent h x = x.coeff 1 := by
  rw [divisorsGhostComponent_apply, Nat.div_self (pos_of_mem h), ghostPolynomial_one]

/-- `w_{m/d}(τ_m(r)) = r ^ (m / d)`. -/
@[simp]
theorem divisorsGhostComponent_teichmuller (h : d ∈ divisors m) (r : R) :
    divisorsGhostComponent h (teichmuller (divisors m) r) = r ^ (m / d) := by
  rw [divisorsGhostComponent_eq_ghostMap, ghostMap_teichmuller]

/-- The ghost components commute with coefficient homomorphisms. -/
@[simp]
theorem divisorsGhostComponent_map (h : d ∈ divisors m) (f : R →+* R')
    (x : BigWittVector (divisors m) R) :
    divisorsGhostComponent h (map f x) = f (divisorsGhostComponent h x) := by
  rw [divisorsGhostComponent_eq_ghostMap, divisorsGhostComponent_eq_ghostMap, ghostMap_map]

/-- `w_{d/e}(F_{m/d}(x)) = w_{m/e}(x)` for `e ∣ d ∣ m`. -/
@[simp]
theorem divisorsGhostComponent_divisorsFrobenius (he : e ∈ divisors d) (hd : d ∈ divisors m)
    (x : BigWittVector (divisors m) R) :
    divisorsGhostComponent he (divisorsFrobenius hd x) =
      divisorsGhostComponent (mem_divisors_trans he hd) x := by
  rw [divisorsFrobenius_apply, divisorsGhostComponent_eq_ghostMap, ghostMap_restrict,
    ghostMap_frobenius, ghostMap_apply, divisorsGhostComponent_apply]
  exact congrArg (ghostPolynomial · x.coeff)
    (Nat.div_mul_div (mem_divisors.1 hd).1 (mem_divisors.1 he).1)

/-- `w_{m/d}(V_{m/c}(x)) = (m / c) w_{c/d}(x)` for `d ∣ c ∣ m`. -/
@[simp]
theorem divisorsGhostComponent_divisorsVerschiebung (hc : c ∈ divisors m) (hd : d ∈ divisors m)
    (h : d ∣ c) (x : BigWittVector (divisors c) R) :
    divisorsGhostComponent hd (divisorsVerschiebung hc x) =
      (m / c : ℕ) * divisorsGhostComponent (mem_divisors.2 ⟨h, ne_zero_of_mem hc⟩) x := by
  rw [← divisorsGhostComponent_divisorsFrobenius (mem_divisors.2 ⟨h, ne_zero_of_mem hc⟩) hc,
    divisorsFrobenius_divisorsVerschiebung, map_mul, map_natCast]

/-- `w_{m/d}(V_{m/c}(x)) = 0` for divisors `c` and `d` of `m` with `d ∤ c`. -/
@[simp]
theorem divisorsGhostComponent_divisorsVerschiebung_of_not_dvd (hc : c ∈ divisors m)
    (hd : d ∈ divisors m) (h : ¬d ∣ c) (x : BigWittVector (divisors c) R) :
    divisorsGhostComponent hd (divisorsVerschiebung hc x) = 0 := by
  rw [divisorsVerschiebung_apply, divisorsGhostComponent_eq_ghostMap]
  refine ghostMap_verschiebung_of_not_dvd _ _ fun h' ↦ h ?_
  exact (Nat.div_dvd_div_iff_left (pos_of_mem (mem_divisors_self (mem_divisors.1 hc).2))
    (mem_divisors.1 hc).1 (mem_divisors.1 hd).1).1 h'

/-! ### The ring `W_1(R)` -/

variable (R) in
/-- The isomorphism `W_1(R) ≃ R` sending a big Witt vector to its only coordinate, which is also
its only ghost component. -/
def divisorsOneEquiv : BigWittVector (divisors 1) R ≃+* R :=
  (RingEquiv.ofBijective ghostMap (ghostMap_bijective_of_isUnit fun n hn ↦ by
    simp [Nat.dvd_one.1 (mem_divisors.1 hn).1])).trans (RingEquiv.piUnique fun _ ↦ R)

@[simp]
theorem divisorsOneEquiv_apply (x : BigWittVector (divisors 1) R) :
    divisorsOneEquiv R x = x.coeff 1 := by
  simp [divisorsOneEquiv, ghostMap_apply]

@[simp]
theorem divisorsOneEquiv_symm_apply (r : R) :
    (divisorsOneEquiv R).symm r = teichmuller (divisors 1) r := by
  rw [RingEquiv.symm_apply_eq, divisorsOneEquiv_apply,
    coeff_one_teichmuller (mem_divisors_self one_ne_zero)]

end TauCeti.BigWittVector
