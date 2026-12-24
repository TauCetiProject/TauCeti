/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.ModP.ModifiedVerschiebung
public import TauCeti.RingTheory.WittVector.ModP.ResidueCoefficient

import TauCeti.LinearAlgebra.Basis.ExtendedIdeal

/-!
# Bases of Witt vectors modulo `p`

Let `k` be a perfect ring of characteristic `p`, and let `R` be a commutative ring in which `p` is
a nonzerodivisor, such that `R / p` is a `k`-algebra. Then `W_n(R) / p` is a `k`-algebra through the
residue coefficient map `ρ_n`. If `R / p` is free over `k`, with a basis given by the classes of
elements `β i` of `R`, then `W_n(R) / p` is free over `k`, with basis the elements `T^s([β i])` for
`s < n`, where `T(a) = [v] V(a)` is the modified Verschiebung of a unit `v` of `R`.

The proof is by induction on `n`. The sequence
`0 → W_n(R) / p → W_(n+1)(R) / p → R / p → 0`, given by `T` and the zeroth coordinate, is exact. The
zeroth coordinate is `k`-linear, and `T` is semilinear for the inverse of the Frobenius of `k`,
which is an automorphism because `k` is perfect.

If `R` is a `W(k)`-algebra with a basis over `W(k)`, then `R / p` is a `k`-algebra through
`WittVector.residueAlgebra`, and the reduction of the basis is a basis of `R / p` over `k`.

## Main definitions

* `WittVector.residueBasis`: the reduction modulo `p` of a basis over `W(k)`, as a basis over `k`.
* `TruncatedWittVector.modPBasis`: the basis `T^s([β i])` of `W_n(R) / p` over `k`.

## References

* L. Hesselholt and I. Madsen, *On the K-theory of local fields*, Ann. of Math. 158 (2003),
  Proposition 3.1.5.
-/

public section

noncomputable section

open Module Submodule
open scoped nonZeroDivisors

namespace WittVector

variable {p : ℕ} [Fact p.Prime]
variable {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
variable {R : Type*} [CommRing R] [Algebra (WittVector p k) R]

attribute [local instance] residueAlgebra

/-- The class in `R / p` of `z • a`, for `z : W(k)`, is the multiple of the class of `a` by the
zeroth coordinate of `z`. -/
private theorem mk_smul (z : WittVector p k) (a : R) :
    (Ideal.Quotient.mk _ (z • a) : ModP R p) = z.coeff 0 • Ideal.Quotient.mk _ a := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, algebraMap_residueAlgebra_coeff_zero]

variable {ι : Type*}

private theorem linearIndependent_mk_basis (b : Basis ι (WittVector p k) R) :
    LinearIndependent k fun i ↦ (Ideal.Quotient.mk _ (b i) : ModP R p) := by
  have hJ : (Ideal.span {(p : WittVector p k)}).map (algebraMap (WittVector p k) R) =
      Ideal.span {(p : R)} := by simp [Ideal.map_span]
  -- Transport the reduction of `b` along `W(k) / p ≃ k`.
  have h := (b.quotient (Ideal.span {(p : WittVector p k)})).linearIndependent
  convert! h.map_of_surjective_injectiveₛ quotientPEquiv
    (AddMonoidHom.ofClass (Ideal.quotEquivOfEq hJ)) quotientPEquiv.surjective
    (Ideal.quotEquivOfEq hJ).injective fun z a ↦ ?_ using 1
  · ext i
    simp [Ideal.quotEquivOfEq_mk]
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hz : quotientPEquiv (Ideal.Quotient.mk _ z) = z.coeff 0 := quotientPEquiv_mk z
    rw [Ideal.Quotient.mk_smul_mk_quotient_map_quotient, hz, ← Algebra.smul_def]
    simp only [AddMonoidHom.coe_ofClass, Ideal.quotEquivOfEq_mk, mk_smul]

/-- **Reduction of a basis modulo `p`.** For a perfect ring `k` of characteristic `p`, the classes
of a basis of `R` over `W(k)` form a basis of `R / p` over `k = W(k) / p`. -/
def residueBasis (b : Basis ι (WittVector p k) R) : Basis ι k (ModP R p) :=
  .mk (linearIndependent_mk_basis b)
    (by
      rintro x -
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      induction b.mem_span a using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨i, rfl⟩ := ha
        exact Submodule.subset_span ⟨i, rfl⟩
      | zero => simp
      | add a a' _ _ h h' => simpa using add_mem h h'
      | smul z a _ h => simpa [mk_smul] using Submodule.smul_mem _ (z.coeff 0) h)

@[simp]
theorem residueBasis_apply (b : Basis ι (WittVector p k) R) (i : ι) :
    residueBasis b i = Ideal.Quotient.mk _ (b i) := by
  rw [residueBasis, Basis.mk_apply]

end WittVector

namespace TruncatedWittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
variable {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p] [Algebra k (ModP R p)]

attribute [local instance] residueCoeffAlgebra

private theorem smul_def {n : ℕ} (x : k) (a : ModP (TruncatedWittVector p n R) p) :
    x • a = residueCoeffHom p R k n x * a := by
  rw [Algebra.smul_def, algebraMap_residueCoeffAlgebra]

/-- The zeroth coordinate `W_(n+1)(R) / p → R / p`, as a `k`-linear map. -/
private def constantCoeffModPₗ (n : ℕ) :
    ModP (TruncatedWittVector p (n + 1) R) p →ₗ[k] ModP R p where
  __ := constantCoeffModP n
  map_smul' x a := by
    simp [Algebra.smul_def, algebraMap_residueCoeffAlgebra]

private theorem coe_constantCoeffModPₗ (n : ℕ) :
    ⇑(constantCoeffModPₗ (p := p) (R := R) (k := k) n) = constantCoeffModP n :=
  (rfl)

/-- The modified Verschiebung is semilinear for the inverse of the Frobenius of `k`. -/
theorem smul_modifiedVerschiebung (v : R) {n : ℕ} (x : k)
    (a : ModP (TruncatedWittVector p n R) p) :
    x • modifiedVerschiebung v n a = modifiedVerschiebung v n (x ^ p • a) := by
  rw [smul_def, smul_def, mul_modifiedVerschiebung, map_frobenius_residueCoeffHom]

/-- The modified Verschiebung, as a semilinear map. -/
private def modifiedVerschiebungₛₗ (v : R) (n : ℕ) :
    ModP (TruncatedWittVector p n R) p →ₛₗ[((frobeniusEquiv k p).symm : k →+* k)]
      ModP (TruncatedWittVector p (n + 1) R) p where
  __ := modifiedVerschiebung v n
  map_smul' x a := by
    simp [smul_modifiedVerschiebung]

private theorem coe_modifiedVerschiebungₛₗ (v : R) (n : ℕ) :
    ⇑(modifiedVerschiebungₛₗ (p := p) (k := k) v n) = modifiedVerschiebung v n :=
  (rfl)

variable {ι : Type*}

/-- The family `T^s([β i])`, for `s < n`, in `W_n(R) / p`. -/
private def modPFamily (v : R) (β : ι → R) (n : ℕ) (j : Fin n × ι) :
    ModP (TruncatedWittVector p n R) p :=
  ModP.map p (WittVector.truncate n)
    ((WittVector.modifiedVerschiebung v)^[j.1]
      (Ideal.Quotient.mk _ (WittVector.teichmuller p (β j.2))))

private theorem modPFamily_zero (v : R) (β : ι → R) (n : ℕ) (i : ι) :
    constantCoeffModP n (modPFamily (p := p) v β (n + 1) (0, i)) = Ideal.Quotient.mk _ (β i) := by
  simp [modPFamily]

private theorem modPFamily_succ (v : R) (β : ι → R) (n : ℕ) (s : Fin n) (i : ι) :
    modPFamily (p := p) v β (n + 1) (s.succ, i) =
      modifiedVerschiebung v n (modPFamily v β n (s, i)) := by
  simp only [modPFamily, Fin.val_succ, Function.iterate_succ_apply',
    map_truncate_modifiedVerschiebung]

/-- The family in length `n + 1` consists of the `[β i]` and of the image under `T` of the family in
length `n`. -/
private theorem exists_modPFamily_comp_eq (v : R) (β : ι → R) (n : ℕ) :
    ∃ e : ι ⊕ Fin n × ι ≃ Fin (n + 1) × ι, modPFamily (p := p) v β (n + 1) ∘ e =
      Sum.elim (fun i ↦ modPFamily v β (n + 1) (0, i))
        (modifiedVerschiebung v n ∘ modPFamily v β n) := by
  refine ⟨(((finSuccEquiv n).prodCongr (.refl ι)).trans optionProdEquiv).symm, ?_⟩
  ext (i | ⟨s, i⟩) <;> simp [modPFamily_succ]

variable (hp : (p : R) ∈ R⁰) {v : R} (hv : IsUnit v) (b : Basis ι k (ModP R p)) {β : ι → R}
  (hβ : ∀ i, Ideal.Quotient.mk _ (β i) = b i)

include hβ in
private theorem constantCoeffModPₗ_comp_modPFamily (n : ℕ) :
    constantCoeffModPₗ (k := k) n ∘ (fun i ↦ modPFamily v β (n + 1) (0, i)) = b :=
  funext fun i ↦ by
    rw [Function.comp_apply, coe_constantCoeffModPₗ, modPFamily_zero, hβ]

include hv in
private theorem ker_constantCoeffModPₗ (n : ℕ) :
    LinearMap.ker (constantCoeffModPₗ (p := p) (R := R) (k := k) n) =
      LinearMap.range (modifiedVerschiebungₛₗ (k := k) v n) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_range, coe_constantCoeffModPₗ,
    coe_modifiedVerschiebungₛₗ, constantCoeffModP_eq_zero_iff_exists_modifiedVerschiebung hv]

include hv hβ in
private theorem span_range_modPFamily (n : ℕ) :
    span k (Set.range (modPFamily (p := p) v β n)) = ⊤ := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    -- The image of `T` is the kernel of the zeroth coordinate, which maps the rest onto a basis.
    have hT : span k (Set.range (modifiedVerschiebung v n ∘ modPFamily (p := p) v β n)) =
        LinearMap.ker (constantCoeffModPₗ (p := p) (R := R) (k := k) n) := by
      rw [ker_constantCoeffModPₗ hv, LinearMap.range_eq_map, ← ih, Submodule.map_span,
        ← Set.range_comp, coe_modifiedVerschiebungₛₗ]
    have hsurj : LinearMap.range (constantCoeffModPₗ (p := p) (R := R) (k := k) n) = ⊤ := by
      rw [LinearMap.range_eq_top, coe_constantCoeffModPₗ]
      exact constantCoeffModP_surjective n
    obtain ⟨e, he⟩ := exists_modPFamily_comp_eq (p := p) v β n
    rw [← e.surjective.range_comp, he, Set.Sum.elim_range, span_union, hT,
      ← LinearMap.map_eq_top_iff hsurj, Submodule.map_span, ← Set.range_comp,
      constantCoeffModPₗ_comp_modPFamily b hβ, b.span_eq]

include hp hv hβ in
private theorem linearIndependent_modPFamily (n : ℕ) :
    LinearIndependent k (modPFamily (p := p) v β n) := by
  induction n with
  | zero => exact linearIndependent_empty_type
  | succ n ih =>
    have hw := constantCoeffModPₗ_comp_modPFamily (v := v) b hβ n ▸ b.linearIndependent
    obtain ⟨e, he⟩ := exists_modPFamily_comp_eq (p := p) v β n
    rw [← linearIndependent_equiv e, he]
    refine (LinearIndependent.of_comp _ hw).sum_type
      (ih.map_of_injective_injectiveₛ (_root_.frobenius k p) (modifiedVerschiebung v n)
        (bijective_frobenius k p).injective (modifiedVerschiebung_injective hp hv n)
        fun x a ↦ by rw [frobenius_def, smul_modifiedVerschiebung])
      ((Submodule.range_ker_disjoint hw).mono_right (span_le.mpr ?_))
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, coe_constantCoeffModPₗ, Function.comp_apply,
      constantCoeffModP_modifiedVerschiebung]

/-- **A basis of `W_n(R) / p`.** Let `p` be a nonzerodivisor of `R`, let `v` be a unit of `R`, and
let the classes of the elements `β i` of `R` form a basis of `R / p` over `k`. Then the elements
`T^s([β i])` for `s < n`, where `T(a) = [v] V(a)`, form a basis of `W_n(R) / p` over `k`, which acts
through the residue coefficient map. -/
def modPBasis (n : ℕ) : Basis (Fin n × ι) k (ModP (TruncatedWittVector p n R) p) :=
  .mk (linearIndependent_modPFamily hp hv b hβ n) (span_range_modPFamily hv b hβ n).ge

@[simp]
theorem modPBasis_apply (n : ℕ) (s : Fin n) (i : ι) :
    modPBasis hp hv b hβ n (s, i) = ModP.map p (WittVector.truncate n)
      ((WittVector.modifiedVerschiebung v)^[s]
        (Ideal.Quotient.mk _ (WittVector.teichmuller p (β i)))) := by
  rw [modPBasis, Basis.mk_apply, modPFamily]

end TruncatedWittVector
