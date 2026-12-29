/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.Determinant.MonoidAlgebra.CoordinateRing
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.Algebra.Algebra.Hom.Pi
public import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Interpolation of determinants from their reductions

Let `A` be a commutative ring with a descending family of ideals `J i` such that `A` is
separated and complete for it: `⋂ᵢ J i = 0`, and every family of residues `aᵢ ∈ A ⧸ J i`
compatible under reduction comes from one element of `A`. A family of determinants `Dᵢ` on
`(A ⧸ J i)[G]`, compatible under reduction as polynomial laws, then comes from exactly one
determinant on `A[G]` (`TauCeti.Determinant.existsUnique_forall_coefficientChange_mk_eq`). The
construction passes through the determinant coordinate ring `Z_A(A[G], d)`: the `Dᵢ` are
classified by compatible algebra maps `Z_A(A[G], d) → A ⧸ J i`, which assemble into one algebra
map to `A`. No topology and no finiteness are involved, and tensor products are never compared
with inverse limits.

If moreover `A` is a topological ring, or just a topological additive group, in which the `J i`
form a basis of neighbourhoods of `0`, and each `Dᵢ` has locally constant characteristic
coefficients, the determinant over `A` is continuous
(`TauCeti.Determinant.isContinuous_of_isLocallyConstant_coefficientChange`). Combined with
uniqueness from Frobenius density, this proves the integral interpolation theorem
(`TauCeti.Determinant.existsUnique_interpolation`): prescribed Frobenius polynomials
`P v ∈ A[X]` whose reductions modulo every `J i` are realized by a determinant with locally
constant coefficients are the Frobenius polynomials of exactly one continuous determinant over
`A`. This is how determinants over complete coefficient rings, such as Hecke algebras, are
built from congruences modulo each `J i`.

## Main results

* `TauCeti.Determinant.existsUnique_forall_coefficientChange_mk_eq`: the inverse-limit
  determinant of a compatible family of determinants over the quotients `A ⧸ J i`.
* `TauCeti.Determinant.existsUnique_interpolation`: integral interpolation from prescribed
  Frobenius polynomials.

## References

* [G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, Example 2.32 and the proof of
  Lemma 3.2](https://arxiv.org/abs/0809.0415)
* [P. Scholze, *On torsion in the cohomology of locally symmetric varieties*, Ann. of Math. 182
  (2015), Corollary 5.1.11](https://annals.math.princeton.edu/wp-content/uploads/annals-v182-n3-p03-p.pdf)
-/

public section

noncomputable section

universe u

open MonoidAlgebra Topology

namespace TauCeti.Determinant

variable {A : Type u} [CommRing A] {G : Type*} {d : ℕ} {ι : Type*} {J : ι → Ideal A}

section InverseLimit

variable [Monoid G] [Preorder ι]

/-- **The inverse-limit determinant.** Let `A` be separated and complete for a descending family
of ideals `J i`, and let `Dᵢ` be determinants on `(A ⧸ J i)[G]` whose reductions from level `j`
to level `i ≤ j` are the `Dᵢ`, as polynomial laws. Then exactly one determinant on `A[G]` reduces
to every `Dᵢ` (Chenevier, proof of Lemma 3.2). -/
theorem existsUnique_forall_coefficientChange_mk_eq (hJ : Antitone J) (hsep : ⨅ i, J i = ⊥)
    (hcomplete : ∀ a : (i : ι) → A ⧸ J i,
      (∀ i j (h : i ≤ j), Ideal.Quotient.factor (hJ h) (a j) = a i) →
        ∃ x : A, ∀ i, Ideal.Quotient.mk (J i) x = a i)
    (D : ∀ i, Determinant (A ⧸ J i) (MonoidAlgebra (A ⧸ J i) G) d)
    (hD : ∀ i j (h : i ≤ j), (D j).coefficientChange (Ideal.Quotient.factor (hJ h)) = D i) :
    ∃! E : Determinant A (MonoidAlgebra A G) d,
      ∀ i, E.coefficientChange (Ideal.Quotient.mk (J i)) = D i := by
  -- The `Dᵢ` are classified by compatible algebra maps `fᵢ : Z_A(A[G], d) → A ⧸ J i`.
  let f i : CoordinateRing A (MonoidAlgebra A G) d →ₐ[A] A ⧸ J i := classifyingAlgHom A (D i)
  have hf i j (h : i ≤ j) (z) : Ideal.Quotient.factor (hJ h) (f j z) = f i z := by
    rw [← Ideal.Quotient.coe_factorₐ A, AlgHom.coe_toRingHom, ← AlgHom.comp_apply,
      comp_classifyingAlgHom, Ideal.Quotient.coe_factorₐ, hD i j h]
  -- The reductions `A → ∏ᵢ A ⧸ J i` are injective, with image the compatible families.
  have hinj : Function.Injective (RingHom.pi fun i ↦ Ideal.Quotient.mk (J i)) :=
    (RingHom.injective_iff_ker_eq_bot _).2 (by rw [Ideal.ker_Pi_Quotient_mk, hsep])
  have hπ : Function.Injective (AlgHom.pi fun i ↦ Ideal.Quotient.mkₐ A (J i)) :=
    fun x y h ↦ hinj (funext fun i ↦ by simpa using congrFun h i)
  -- Hence the `fᵢ` lift uniquely to an algebra map `F : Z_A(A[G], d) → A`.
  obtain ⟨F, hF⟩ := AlgHom.exists_forall_comp_eq_of_injective_pi hπ (φ := f) fun z ↦
    hcomplete (fun i ↦ f i z) fun i j h ↦ hf i j h z
  have hFuniq (F₁ : CoordinateRing A (MonoidAlgebra A G) d →ₐ[A] A)
      (h : ∀ i, (Ideal.Quotient.mkₐ A (J i)).comp F₁ = f i) : F₁ = F :=
    AlgHom.ext fun z ↦ hinj <| funext fun i ↦ by
      rw [RingHom.pi_apply, RingHom.pi_apply, ← Ideal.Quotient.mkₐ_eq_mk A, ← AlgHom.comp_apply,
        h, ← AlgHom.comp_apply, hF]
  -- A determinant over `A` reduces to `Dᵢ` exactly when its classifying map lifts `fᵢ`.
  have hred (E : Determinant A (MonoidAlgebra A G) d) i :
      E.coefficientChange (Ideal.Quotient.mk (J i)) = D i ↔
        (Ideal.Quotient.mkₐ A (J i)).comp (classifyingAlgHom A E) = f i := by
    have hmk : ((Ideal.Quotient.mkₐ A (J i) : A →ₐ[A] A ⧸ J i) : A →+* A ⧸ J i) =
        Ideal.Quotient.mk (J i) :=
      Ideal.Quotient.mkₐ_toRingHom A (J i)
    rw [comp_classifyingAlgHom, hmk, classifyingAlgHom_injective.eq_iff]
  refine ⟨CoordinateRing.algHomEquivDeterminant A _ d F, fun i ↦ (hred _ i).2 ?_,
    fun E hE ↦ ?_⟩
  · rw [classifyingAlgHom_self, Equiv.symm_apply_apply, hF]
  · rw [← (CoordinateRing.algHomEquivDeterminant A _ d).apply_symm_apply E,
      ← classifyingAlgHom_self, hFuniq _ fun i ↦ (hred E i).1 (hE i)]

end InverseLimit

section Interpolation

variable [Group G] [TopologicalSpace G] [Preorder ι]

/-- **Integral interpolation.** Let `A` be a commutative ring with a topology making its additive
group a topological group (for instance a topological ring), separated and complete for a
descending family of ideals `J r` that form a basis of neighbourhoods of `0`, and let
`Frob : V → G` be a family of elements whose conjugates are dense in `G`. Fix polynomials
`P v ∈ A[X]`, and suppose that for every `r` some determinant `D r` on `(A ⧸ J r)[G]` has
locally constant characteristic coefficients and characteristic polynomial `P v mod J r` at every
`Frob v`. Then exactly one continuous determinant on `A[G]` has characteristic polynomial `P v`
at every `Frob v` (Scholze, Corollary 5.1.11). -/
theorem existsUnique_interpolation {V : Type*} [TopologicalSpace A] [IsTopologicalAddGroup A]
    (J : ι → Ideal A) (hJ : Antitone J)
    (hbasis : (𝓝 (0 : A)).HasBasis (fun _ ↦ True) fun r ↦ (J r : Set A))
    (hsep : ⨅ r, J r = ⊥)
    (hcomplete : ∀ a : (r : ι) → A ⧸ J r,
      (∀ r s (h : r ≤ s), Ideal.Quotient.factor (hJ h) (a s) = a r) →
        ∃ x : A, ∀ r, Ideal.Quotient.mk (J r) x = a r)
    (Frob : V → G) (hdense : Dense {g : G | ∃ v h, g = h * Frob v * h⁻¹})
    (P : V → Polynomial A) (D : ∀ r, Determinant (A ⧸ J r) (MonoidAlgebra (A ⧸ J r) G) d)
    (hD : ∀ r i, IsLocallyConstant fun g : G ↦
      ((D r).charpoly (MonoidAlgebra.of (A ⧸ J r) G g)).coeff i)
    (hP : ∀ r v, (D r).charpoly (MonoidAlgebra.of (A ⧸ J r) G (Frob v)) =
      (P v).map (Ideal.Quotient.mk (J r))) :
    ∃! E : Determinant A (MonoidAlgebra A G) d,
      E.IsContinuous ∧ ∀ v, E.charpoly (MonoidAlgebra.of A G (Frob v)) = P v := by
  have : T2Space A := IsTopologicalAddGroup.t2Space_of_zero_sep fun x hx ↦ by
    obtain ⟨r, hr⟩ : ∃ r, x ∉ J r := by
      by_contra! h
      exact hx (by simpa [hsep] using (Submodule.mem_iInf J).2 h)
    exact ⟨J r, hbasis.mem_of_mem trivial, hr⟩
  -- The `D r` are compatible: at each level both sides have the reduced Frobenius polynomials.
  have hcompat r s (h : r ≤ s) :
      (D s).coefficientChange (Ideal.Quotient.factor (hJ h)) = D r := by
    refine eq_of_charpoly_frobenius_of_isLocallyConstant Frob hdense _ _ (fun i ↦ ?_) (hD r)
      fun v ↦ ?_
    · simp only [charpoly_coefficientChange_of, Polynomial.coeff_map]
      exact (hD s i).comp (Ideal.Quotient.factor (hJ h))
    · rw [charpoly_coefficientChange_of, hP, hP, Polynomial.map_map,
        Ideal.Quotient.factor_comp_mk]
  obtain ⟨E, hE, -⟩ := existsUnique_forall_coefficientChange_mk_eq hJ hsep hcomplete D hcompat
  have hEP v : E.charpoly (MonoidAlgebra.of A G (Frob v)) = P v := by
    ext k
    refine (RingHom.injective_iff_ker_eq_bot (RingHom.pi fun r ↦ Ideal.Quotient.mk (J r))).2
      (by rw [Ideal.ker_Pi_Quotient_mk, hsep]) (funext fun r ↦ ?_)
    rw [RingHom.pi_apply, RingHom.pi_apply, ← Polynomial.coeff_map, ← Polynomial.coeff_map,
      ← charpoly_coefficientChange_of, hE r, hP]
  have hEc : E.IsContinuous :=
    isContinuous_of_isLocallyConstant_coefficientChange
      (fun U hU ↦ by simpa using hbasis.mem_iff.1 hU) E fun r k ↦ by
        rw [hE r]
        exact hD r k
  exact ⟨E, ⟨hEc, hEP⟩, fun E' hE' ↦
    eq_of_charpoly_frobenius Frob hdense E' E hE'.1 hEc fun v ↦ by rw [hE'.2, hEP]⟩

end Interpolation

end TauCeti.Determinant
