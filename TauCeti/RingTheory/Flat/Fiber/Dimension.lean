/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Extension.Presentation.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.RingTheory.CohenMacaulay.RegularSequence
import TauCeti.RingTheory.CohenMacaulay.Ring
import TauCeti.RingTheory.Flat.Localization
import TauCeti.RingTheory.Flat.QuotSMulTop
import TauCeti.RingTheory.KrullDimension.Fiber
import TauCeti.RingTheory.KrullDimension.Presentation

/-!
# Flatness from the number of equations and the dimension of the fibres

Let `R` be a commutative ring, and let `A` be presented over `R` by `n + c` generators and `c`
relations. If every fibre of `A` over `R` has dimension at most `n`, then `A` is flat over `R`. The
ring `R` is arbitrary: it can be singular and it need not be Noetherian.

Suppose first that `R` is Noetherian. Let `m` be a prime of `A` over `p` in `R` that is a closed
point of its fibre, and let `S` be the local ring of `R[x₁, …, x_{n+c}]` at the preimage of `m`. The
closed fibre `S ⧸ p S` is Cohen–Macaulay of dimension `n + c`. The quotient of `S ⧸ p S` by the `c`
relations has dimension at most `n`, so the relations are a regular sequence on `S ⧸ p S`. Since `S`
is flat over `R_p`, the quotient `A_m` of `S` by the relations is flat over `R_p`
(`Module.Flat.quotient_ofList_smul_top_of_isWeaklyRegular_quotient`).

A general `R` contains the finitely generated ring `R₀` of the coefficients of the relations, and
`A = R ⊗[R₀] A₀` for the algebra `A₀` with the same presentation over `R₀`. The dimension of a fibre
does not change under an extension of the residue field. Hence the Noetherian case applies to `A₀`
at each prime that lies under a prime of `A`. At the other primes `A₀` need not be flat over `R₀`.

## Main results

* `Algebra.Presentation.flat_localization_atPrime_of_ringKrullDim_fiber_le`: the statement at one
  prime of `A`.
* `Algebra.Presentation.flat_of_ringKrullDim_fiber_le`: `A` is flat over `R`.

## References

* [The Stacks Project, Lemma 10.136.13](https://stacks.math.columbia.edu/tag/00SV): a relative
  global complete intersection is flat.
* H. Matsumura, *Commutative Ring Theory*, Theorem 22.5 and its Corollary.
-/

public section

open IsLocalRing RingTheory.Sequence TensorProduct

/-- The dimension of `S ⧸ I` modulo the kernel of a surjection `f : S → B` is the dimension of
`B ⧸ f(I) B`. -/
private theorem Ideal.ringKrullDim_quotient_quotient_map_ker {S B : Type*} [CommRing S]
    [CommRing B] {f : S →+* B} (hf : Function.Surjective f) (I : Ideal S) :
    ringKrullDim ((S ⧸ I) ⧸ (RingHom.ker f).map (Ideal.Quotient.mk I)) =
      ringKrullDim (B ⧸ I.map f) :=
  (DoubleQuot.quotQuotEquivComm I (RingHom.ker f)).ringKrullDim.trans
    (Ideal.quotientEquiv _ _ (RingHom.quotientKerEquivOfSurjective hf) (by
      rw [Ideal.map_map]
      rfl)).ringKrullDim

/-- A ring isomorphic to a Cohen–Macaulay local ring `A` is a Cohen–Macaulay local ring of the same
dimension. -/
private theorem RingEquiv.isCohenMacaulay_self_and_ringKrullDim_eq {A B : Type*} [CommRing A]
    [CommRing B] (e : A ≃+* B) [IsLocalRing A] [TauCeti.Ring.IsCohenMacaulay A] :
    ∃ _ : IsLocalRing B, Module.IsCohenMacaulay B B ∧
      _root_.ringKrullDim B = _root_.ringKrullDim A := by
  have h : IsLocalRing B := e.isLocalRing
  have := e.isCohenMacaulay
  exact ⟨h, TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.1 inferInstance, e.ringKrullDim.symm⟩

/-- Let `Q` be a prime of `R[xᵢ]` over `p` that is a closed point of its fibre. Then the closed
fibre of the local ring at `Q` is Cohen–Macaulay, and its dimension is the number of variables. -/
private theorem MvPolynomial.isCohenMacaulay_localization_quotient_map {R ι : Type*} [CommRing R]
    [Finite ι] (p : Ideal R) [p.IsPrime] (Q' : Ideal (p.Fiber (MvPolynomial ι R))) [Q'.IsMaximal]
    (Q : Ideal (MvPolynomial ι R)) [Q.IsPrime]
    (hQ : Q'.comap (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight :
      MvPolynomial ι R →ₐ[R] p.Fiber (MvPolynomial ι R))) = Q) :
    ∃ _ : IsLocalRing (Localization.AtPrime Q ⧸ p.map (algebraMap R (Localization.AtPrime Q))),
      Module.IsCohenMacaulay
        (Localization.AtPrime Q ⧸ p.map (algebraMap R (Localization.AtPrime Q)))
        (Localization.AtPrime Q ⧸ p.map (algebraMap R (Localization.AtPrime Q))) ∧
      ringKrullDim (Localization.AtPrime Q ⧸ p.map (algebraMap R (Localization.AtPrime Q))) =
        Nat.card ι := by
  subst hQ
  -- The fibre is a polynomial ring over the residue field.
  let e := (algebraTensorAlgEquiv (σ := ι) R p.ResidueField).toRingEquiv
  have : TauCeti.Ring.IsCohenMacaulay (p.Fiber (MvPolynomial ι R)) :=
    have : IsRegularRing (MvPolynomial ι p.ResidueField) := inferInstance
    e.isCohenMacaulay_iff.2 .of_isRegularRing
  have hdim : ringKrullDim (Localization.AtPrime Q') = Nat.card ι := by
    refine (IsLocalization.AtPrime.ringKrullDim_eq_height Q' (Localization.AtPrime Q')).trans ?_
    rw [← e.symm.height_comap Q']
    have := Ideal.comap_isMaximal_of_equiv e.symm (p := Q')
    exact congrArg _ (height_eq_natCard_of_isMaximal _)
  let := Localization.AtPrime.algebraOfLiesOver p (Q'.comap (RingHomClass.toRingHom
    (Algebra.TensorProduct.includeRight : MvPolynomial ι R →ₐ[R] p.Fiber (MvPolynomial ι R))))
  obtain ⟨h, hCM, hd⟩ := RingEquiv.isCohenMacaulay_self_and_ringKrullDim_eq
    (A := Localization.AtPrime Q') (Ideal.Fiber.localizationAlgEquivQuotient p Q').toRingEquiv
  exact ⟨h, hCM, hd.trans hdim⟩

namespace Algebra.Presentation

variable {n : ℕ} {R A ι σ : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The local ring of `A` at `m` is the quotient of the local ring of the polynomial ring at the
preimage of `m` by the relations. -/
private theorem exists_localization_surjective [Fintype σ] (P : Presentation R A ι σ) (m : Ideal A)
    [m.IsPrime] : ∃ φ : Localization.AtPrime (m.under P.Ring) →ₐ[R] Localization.AtPrime m,
      Function.Surjective φ ∧ RingHom.ker (φ : _ →+* Localization.AtPrime m) = Ideal.ofList
        (Finset.univ.toList.map (algebraMap P.Ring (Localization.AtPrime (m.under P.Ring)) ∘
          P.relation)) := by
  let Q := m.under P.Ring
  have : IsLocalization (Q.primeCompl.map (algebraMap P.Ring A)) (Localization.AtPrime m) := by
    rw [Ideal.map_primeCompl_comap_of_surjective _ P.algebraMap_surjective m]
    infer_instance
  let φ : Localization.AtPrime Q →+* Localization.AtPrime m :=
    IsLocalization.map _ (algebraMap P.Ring A) Q.primeCompl.le_comap_map
  have hφ (r : R) : φ (algebraMap R _ r) = algebraMap R _ r := by
    rw [IsScalarTower.algebraMap_apply R P.Ring (Localization.AtPrime Q), IsLocalization.map_eq,
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  refine ⟨{ φ with commutes' := hφ },
    IsLocalization.map_surjective_of_surjective _ _ _ P.algebraMap_surjective, ?_⟩
  have hrel : RingHom.ker (algebraMap P.Ring A) = Ideal.span (Set.range P.relation) :=
    P.span_range_relation_eq_ker.symm
  refine (IsLocalization.ker_map (S := Localization.AtPrime Q) (Localization.AtPrime m)
    (algebraMap P.Ring A) rfl).trans ?_
  rw [hrel, Ideal.map_span]
  congr 1
  ext x
  simp [Q]

variable [Finite ι] [Finite σ] [IsNoetherianRing R]

/-- `flat_localization_atPrime_of_ringKrullDim_fiber_le` at a closed point `M` of the fibre. -/
private theorem flat_localization_atPrime_of_isMaximal (P : Presentation R A ι σ)
    (hP : Nat.card ι = n + Nat.card σ) (p : Ideal R) [p.IsPrime]
    (hfib : ringKrullDim (p.Fiber A) ≤ n) (M : Ideal (p.Fiber A)) [M.IsMaximal] (m : Ideal A)
    [m.IsPrime] [m.LiesOver p]
    (hM : M.comap (Algebra.TensorProduct.includeRight : A →ₐ[R] p.Fiber A).toRingHom = m) :
    Module.Flat R (Localization.AtPrime m) := by
  have : Fintype σ := Fintype.ofFinite σ
  let Q := m.under P.Ring
  have : Q.LiesOver p := ⟨by rw [Ideal.under_under, ← Ideal.over_def m p]⟩
  let S := Localization.AtPrime Q
  let T := Localization.AtPrime p
  let : Algebra T S := Localization.AtPrime.algebraOfLiesOver p Q
  have : IsLocalHom (algebraMap T S) := by
    rw [Localization.AtPrime.algebraMap_eq p Q]
    infer_instance
  let I := p.map (algebraMap R S)
  have hI : (maximalIdeal T).map (algebraMap T S) = I := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  -- The closed fibre `S ⧸ I` is Cohen–Macaulay of dimension `Nat.card ι`.
  let ψ : p.Fiber P.Ring →ₐ[p.ResidueField] p.Fiber A :=
    Algebra.TensorProduct.map (.id _ _) (IsScalarTower.toAlgHom R P.Ring A)
  have hψ : Function.Surjective ψ :=
    Algebra.TensorProduct.map_surjective _ _ Function.surjective_id P.algebraMap_surjective
  have : (M.comap ψ.toRingHom).IsMaximal := Ideal.comap_isMaximal_of_surjective ψ.toRingHom hψ
  obtain ⟨_, hCM, hdim⟩ := MvPolynomial.isCohenMacaulay_localization_quotient_map p
    (M.comap ψ.toRingHom) Q <| by
      ext x
      simp only [Q, ← hM, Ideal.under_def, Ideal.mem_comap]
      exact iff_of_eq (congrArg (· ∈ M) (Algebra.TensorProduct.map_tmul ..))
  -- The relations lower this dimension by their number, so they are a regular sequence on `S ⧸ I`.
  obtain ⟨φ, hφ, hker⟩ := P.exists_localization_surjective m
  set rs : List S := Finset.univ.toList.map (algebraMap P.Ring S ∘ P.relation)
  have hmem : ∀ r ∈ rs.map (algebraMap S (S ⧸ I)), r ∈ maximalIdeal (S ⧸ I) := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    have : IsLocalHom (algebraMap S (S ⧸ I)) := .of_surjective _ Ideal.Quotient.mk_surjective
    refine (map_mem_nonunits_iff (algebraMap S (S ⧸ I)) _).2
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff S Q _).2 ?_)
    exact (congrArg (· ∈ m) (P.relation_mem_ker i)).mpr m.zero_mem
  have hreg : IsRegular (S ⧸ I) (rs.map (algebraMap S (S ⧸ I))) := by
    refine hCM.isRegular_of_ringKrullDim_quotient_add_length_le _ hmem ?_
    have hB : ringKrullDim
        (Localization.AtPrime m ⧸ I.map (φ : S →+* Localization.AtPrime m)) ≤ n := by
      rw [Ideal.map_map, φ.comp_algebraMap]
      exact (p.ringKrullDim_localization_quotient_map_le_ringKrullDim_fiber m).trans hfib
    have hle := (Ideal.ringKrullDim_quotient_quotient_map_ker hφ I).trans_le hB
    have hlen : (rs.map (algebraMap S (S ⧸ I))).length = Nat.card σ := by
      simp [rs, Nat.card_eq_fintype_card]
    rw [hdim, hP, hlen, ← Ideal.map_ofList, ← hker, Nat.cast_add]
    exact add_le_add_left hle _
  have hreg' : IsWeaklyRegular
      (S ⧸ ((maximalIdeal T).map (algebraMap T S) • ⊤ : Submodule S S)) rs :=
    ((Submodule.quotEquivOfEq _ I (by rw [hI, smul_eq_mul, Ideal.mul_top])).isWeaklyRegular_congr
      rs).2 ((isWeaklyRegular_map_algebraMap_iff _ _ rs).1 hreg.toIsWeaklyRegular)
  -- The quotient of the flat `R_p`-algebra `S` by the relations is therefore flat.
  have := Module.Flat.quotient_ofList_smul_top_of_isWeaklyRegular_quotient hreg'
  have := Module.Flat.trans R T (S ⧸ (Ideal.ofList rs • ⊤ : Submodule S S))
  let E : (S ⧸ (Ideal.ofList rs • ⊤ : Submodule S S)) ≃ₗ[R] Localization.AtPrime m :=
    (Submodule.quotEquivOfEq _ (RingHom.ker (φ : S →+* Localization.AtPrime m)) (by
      rw [smul_eq_mul, Ideal.mul_top, ← hker])).restrictScalars R ≪≫ₗ
      (Ideal.quotientKerAlgEquivOfSurjective hφ).toLinearEquiv
  exact .of_linearEquiv E.symm

/-- `flat_localization_atPrime_of_ringKrullDim_fiber_le` over a Noetherian ring. -/
private theorem flat_localization_atPrime_of_isNoetherianRing (P : Presentation R A ι σ)
    (hP : Nat.card ι = n + Nat.card σ) (q : Ideal A) [q.IsPrime]
    (hfib : ringKrullDim ((q.under R).Fiber A) ≤ n) : Module.Flat R (Localization.AtPrime q) := by
  let p := q.under R
  obtain ⟨Q, _, hQ⟩ : ∃ Q : Ideal (p.Fiber A), Q.IsPrime ∧
      Q.comap (Algebra.TensorProduct.includeRight : A →ₐ[R] p.Fiber A).toRingHom = q :=
    ⟨_, ((PrimeSpectrum.primesOverOrderIsoFiber R A p) ⟨q, ‹_›, ⟨rfl⟩⟩).isPrime,
      (PrimeSpectrum.coe_primesOverOrderIsoFiber_symm_apply p _).symm.trans
        (congrArg Subtype.val ((PrimeSpectrum.primesOverOrderIsoFiber R A p).symm_apply_apply _))⟩
  -- A closed point `M` of the fibre in the closure of `q` is sufficient.
  obtain ⟨M, _, hM⟩ := Ideal.exists_le_maximal Q (Ideal.IsPrime.ne_top inferInstance)
  let m := M.comap (Algebra.TensorProduct.includeRight : A →ₐ[R] p.Fiber A).toRingHom
  have : m.LiesOver p := ⟨(Ideal.over_def M p).trans <| by
    rw [Ideal.under_def, Ideal.under_def, Ideal.comap_comap]
    exact congrArg M.comap (Algebra.TensorProduct.includeRight.comp_algebraMap).symm⟩
  have := P.flat_localization_atPrime_of_isMaximal hP p hfib M m rfl
  exact .localization_atPrime_of_le (hQ ▸ Ideal.comap_mono hM)

omit [IsNoetherianRing R] in
/-- The criterion for flatness at a prime from the dimension of the fibre is invariant under an
isomorphism of `R`-algebras. -/
private theorem flat_localization_atPrime_of_algEquiv {B : Type*} [CommRing B] [Algebra R B]
    (e : B ≃ₐ[R] A) {d : WithBot ℕ∞}
    (h : ∀ (q : Ideal B) [q.IsPrime], ringKrullDim ((q.under R).Fiber B) ≤ d →
      Module.Flat R (Localization.AtPrime q))
    (q : Ideal A) [q.IsPrime] (hfib : ringKrullDim ((q.under R).Fiber A) ≤ d) :
    Module.Flat R (Localization.AtPrime q) := by
  let q' := q.comap e.toAlgHom.toRingHom
  have hq : q'.under R = q.under R := by
    rw [Ideal.under_def, Ideal.under_def, Ideal.comap_comap]
    exact congrArg q.comap e.toAlgHom.comp_algebraMap
  have hdim (p : Ideal R) [p.IsPrime] (hp : p = q.under R) : ringKrullDim (p.Fiber B) ≤ d := by
    subst hp
    exact (RingEquiv.ringKrullDim (Algebra.TensorProduct.congr
      (.refl : (q.under R).ResidueField ≃ₐ[R] _) e).toRingEquiv).trans_le hfib
  have : Module.Flat R (Localization.AtPrime q') := h q' (hdim _ hq)
  have he : q'.primeCompl.map e = q.primeCompl :=
    Ideal.map_primeCompl_comap_of_surjective e.toAlgHom.toRingHom e.surjective q
  exact .of_linearEquiv (IsLocalization.algEquivOfAlgEquiv (Localization.AtPrime q')
    (Localization.AtPrime q) e he).symm.toLinearEquiv

omit [IsNoetherianRing R] in
/-- **Flatness at a prime from the dimension of the fibre.** Let `A` be presented over a commutative
ring `R` by `n + c` generators and `c` relations. Let `q` be a prime of `A` such that the fibre of
`A` over `q ∩ R` has dimension at most `n`. Then `A_q` is flat over `R`. -/
theorem flat_localization_atPrime_of_ringKrullDim_fiber_le (P : Presentation R A ι σ)
    (hP : Nat.card ι = n + Nat.card σ) (q : Ideal A) [q.IsPrime]
    (hfib : ringKrullDim ((q.under R).Fiber A) ≤ n) : Module.Flat R (Localization.AtPrime q) := by
  -- Descend the presentation to the finitely generated ring `P.Core` of its coefficients.
  let A₀ := P.ModelOfHasCoeffs P.Core
  have : IsNoetherianRing P.Core := Algebra.FiniteType.isNoetherianRing ℤ _
  refine flat_localization_atPrime_of_algEquiv (B := R ⊗[P.Core] A₀)
    (P.tensorModelOfHasCoeffsEquiv P.Core) (fun q' _ hfib ↦ ?_) q hfib
  let q₀ := q'.comap (Algebra.TensorProduct.includeRight : A₀ →ₐ[P.Core] R ⊗[P.Core] A₀).toRingHom
  have hq : q₀.under P.Core = (q'.under R).under P.Core := by
    rw [Ideal.under_under, Ideal.under_def, Ideal.under_def, Ideal.comap_comap]
    exact congrArg q'.comap (Algebra.TensorProduct.includeRight.comp_algebraMap)
  -- The fibre of `A₀` below `q'` has the dimension of the fibre of `R ⊗ A₀` at `q'`.
  have hdim (p : Ideal P.Core) [p.IsPrime] (hp : p = (q'.under R).under P.Core) :
      ringKrullDim (p.Fiber A₀) ≤ n := by
    subst hp
    rwa [← Ideal.ringKrullDim_fiber_tensorProduct (q'.under R)]
  have := (naive : Presentation P.Core A₀ ι σ).flat_localization_atPrime_of_isNoetherianRing
    hP q₀ (hdim _ hq)
  exact .localization_atPrime_tensorProduct q'

omit [IsNoetherianRing R] in
/-- **Flatness from the dimension of the fibres.** Let `A` be presented over a commutative ring `R`
by `n + c` generators and `c` relations. If every fibre of `A` over `R` has dimension at most `n`,
then `A` is flat over `R`. -/
@[stacks 00SV]
theorem flat_of_ringKrullDim_fiber_le (P : Presentation R A ι σ) (hP : Nat.card ι = n + Nat.card σ)
    (hfib : ∀ (p : Ideal R) [p.IsPrime], ringKrullDim (p.Fiber A) ≤ n) : Module.Flat R A :=
  Module.flat_of_isLocalized_maximal A A (fun m _ ↦ Localization.AtPrime m)
    (fun m _ ↦ Algebra.linearMap A (Localization.AtPrime m)) fun m _ ↦
      P.flat_localization_atPrime_of_ringKrullDim_fiber_le hP m (hfib _)

end Algebra.Presentation
