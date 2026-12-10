/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Divisors
public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Cofinal
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Map
public import TauCeti.RingTheory.Polynomial.FamilyLimit.AdicCompletion
import TauCeti.Algebra.Group.Pow
import TauCeti.RingTheory.AdicCompletion.InitialTopology
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# The full cyclotomic completion as a limit of adic completions

For an index `f` of the cyclotomic completion `R[q]^S`, an element of `R[q]^S` has residues modulo
all powers of `f`, so it has an image in Mathlib's `(f)`-adic completion of `R[q]`
(`TauCeti.CycloCompletion.toAdicCompletion`). For indices `f ∣ g` these images are compatible with
the map from the `(g)`-adic to the `(f)`-adic completion induced by the identity of `R[q]`
(`TauCeti.CycloCompletion.mapₐ_id_toAdicCompletion`). When the powers of `f` are cofinal among the
indices the map is an isomorphism (`TauCeti.CycloCompletion.adicCompletionEquiv`). For a positive
order `m` this applies to `f = q ^ m - 1` and the divisors of `m`, the orders of its cyclotomic
factors: the completion at the divisors of `m` is the `(q ^ m - 1)`-adic completion
(`TauCeti.CycloCompletion.divisorsAdicEquiv`).

For `m ∣ n` the identity of `R[q]` induces the transition from the `(q ^ n - 1)`-adic to the
`(q ^ m - 1)`-adic completion (`TauCeti.CycloCompletion.orderAdicTransition`). The order-adic
limit `TauCeti.CycloCompletion.OrderAdicLimit R` is the subalgebra of the product of these
completions over the positive orders cut out by the transitions, with the topology induced from the
adic topologies of the factors. Habiro's full completion `R[q]^{n > 0}` is this limit
(`TauCeti.CycloCompletion.orderAdicEquiv`). The coordinate of an element at `m` is its image in the
`(q ^ m - 1)`-adic completion, which is its restriction to the divisors of `m`; conversely, the
residue modulo an index `f` is read off the coordinate at any order over whose divisors `f` is an
index. No hypothesis on `R` is needed.

## Main definitions

* `TauCeti.CycloCompletion.toAdicCompletion hf`: for an index `f` of `R[q]^S`, the map from `R[q]^S`
  to the `(f)`-adic completion of `R[q]`.
* `TauCeti.CycloCompletion.adicCompletionEquiv hf hSf`: when the powers of `f` are cofinal, the
  isomorphism of `R[q]^S` with the `(f)`-adic completion of `R[q]`.
* `TauCeti.CycloCompletion.divisorsAdicEquiv R hm`: the isomorphism of the completion at the
  divisors of a positive `m` with the `(q ^ m - 1)`-adic completion of `R[q]`.
* `TauCeti.CycloCompletion.orderAdicTransition R h`: for `m ∣ n`, the transition from the
  `(q ^ n - 1)`-adic to the `(q ^ m - 1)`-adic completion.
* `TauCeti.CycloCompletion.orderAdicCompatSubalgebra R` and its type
  `TauCeti.CycloCompletion.OrderAdicLimit R`: the order-adic limit, with its coordinates
  `OrderAdicLimit.proj m`, the map `OrderAdicLimit.lift φ hφ` induced by algebra maps `φ m`
  compatible with the transitions, and its polynomial map `OrderAdicLimit.fromPoly`.
* `TauCeti.CycloCompletion.orderAdicEquiv R`: the comparison
  `R[q]^{n > 0} ≃A[R] OrderAdicLimit R`.

## Main results

* `TauCeti.CycloCompletion.evalₐ_toAdicCompletion`,
  `TauCeti.CycloCompletion.toAdicCompletion_fromPoly`,
  `TauCeti.CycloCompletion.toAdicCompletion_restrict`,
  `TauCeti.CycloCompletion.mapₐ_id_toAdicCompletion`,
  `TauCeti.CycloCompletion.continuous_toAdicCompletion`: the residues, the polynomial equation,
  order restriction, compatibility for indices `f ∣ g`, and continuity of the map to the adic
  completion.
* `TauCeti.CycloCompletion.adicCompletionEquiv_apply`,
  `TauCeti.CycloCompletion.proj_adicCompletionEquiv_symm`,
  `TauCeti.CycloCompletion.adicCompletionEquiv_fromPoly`,
  `TauCeti.CycloCompletion.adicCompletionEquiv_symm_of`,
  `TauCeti.CycloCompletion.isHomeomorph_adicCompletionEquiv`: the isomorphism with an adic
  completion, its inverse, its polynomial equations, and continuity in both directions.
* `TauCeti.CycloCompletion.divisorsAdicEquiv_apply`,
  `TauCeti.CycloCompletion.proj_divisorsAdicEquiv_symm`,
  `TauCeti.CycloCompletion.divisorsAdicEquiv_fromPoly`,
  `TauCeti.CycloCompletion.divisorsAdicEquiv_symm_of`,
  `TauCeti.CycloCompletion.isHomeomorph_divisorsAdicEquiv`: the same for the divisor-set adic
  equivalence.
* `TauCeti.CycloCompletion.orderAdicTransition_of`,
  `TauCeti.CycloCompletion.evalₐ_orderAdicTransition`,
  `TauCeti.CycloCompletion.orderAdicTransition_self`,
  `TauCeti.CycloCompletion.orderAdicTransition_comp`,
  `TauCeti.CycloCompletion.continuous_orderAdicTransition`: the polynomial equation, residues,
  identity, composition and continuity of the transitions.
* `TauCeti.CycloCompletion.orderAdicTransition_toAdicCompletion`,
  `TauCeti.CycloCompletion.orderAdicTransition_divisorsAdicEquiv`: the transitions correspond to
  order restriction.
* `TauCeti.CycloCompletion.mem_orderAdicCompatSubalgebra`,
  `TauCeti.CycloCompletion.OrderAdicLimit.ext`,
  `TauCeti.CycloCompletion.OrderAdicLimit.proj_lift`,
  `TauCeti.CycloCompletion.OrderAdicLimit.algHom_ext`,
  `TauCeti.CycloCompletion.OrderAdicLimit.lift_unique`,
  `TauCeti.CycloCompletion.OrderAdicLimit.orderAdicTransition_proj`,
  `TauCeti.CycloCompletion.OrderAdicLimit.proj_fromPoly`,
  `TauCeti.CycloCompletion.OrderAdicLimit.continuous_iff`,
  `TauCeti.CycloCompletion.OrderAdicLimit.continuous_proj`: membership, extensionality, the
  universal property, the transition equation, the polynomial equation and the topology of the
  order-adic limit.
* `TauCeti.CycloCompletion.OrderAdicLimit.restrict_divisorsAdicEquiv_symm_proj`,
  `TauCeti.CycloCompletion.OrderAdicLimit.proj_divisorsAdicEquiv_symm_eq`: through the
  isomorphisms with the completions at the divisor sets, the coordinates restrict to one another,
  and the residue modulo an index does not depend on the coordinate it is read off.
* `TauCeti.CycloCompletion.proj_orderAdicEquiv`, `TauCeti.CycloCompletion.orderAdicEquiv_fromPoly`,
  `TauCeti.CycloCompletion.orderAdicEquiv_symm_fromPoly`,
  `TauCeti.CycloCompletion.proj_orderAdicEquiv_symm`,
  `TauCeti.CycloCompletion.restrict_orderAdicEquiv_symm`: the coordinates of the comparison, its
  polynomial equations, and the reconstruction equations of its inverse.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §1, p. 1128, and §4, p. 1136.
-/

public section

open Polynomial

namespace TauCeti

namespace CycloCompletion

open PolyFamilyLimit

/-! ### The image in the adic completion at an index -/

section AdicCompletion

variable {R : Type*} [CommRing R] {S T : Set ℕ} {f : R[X]}

/-- The image of `R[q]^S` in the `(f)`-adic completion of `R[q]`, for an index `f`: an element goes
to the adic element with the same residues modulo the powers of `f`. -/
noncomputable def toAdicCompletion (hf : f ∈ cycloIndex R S) :
    CycloCompletion R S →ₐ[R] AdicCompletion (Ideal.span {f}) R[X] :=
  (powAdicCompletionEquiv R f).toAlgHom.comp
    (reduce cycloIndex.directed_dvd fun k ↦ ⟨⟨f ^ k, pow_mem hf k⟩, dvd_rfl⟩)

/-- The coordinate equation: the residue modulo `(f) ^ k` of the image of `x` is the residue of `x`
modulo any index `g` divisible by `f ^ k`, reduced modulo `f ^ k`. -/
theorem evalₐ_toAdicCompletion (hf : f ∈ cycloIndex R S) {k : ℕ} {g : cycloIndex R S}
    (hg : f ^ k ∣ g) (x : CycloCompletion R S) :
    AdicCompletion.evalₐ _ k (toAdicCompletion hf x) =
      powQuotEquiv f k (AdjoinRoot.algHomOfDvd R (g : R[X]) (f ^ k) hg (proj g x)) := by
  rw [toAdicCompletion, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, evalₐ_powAdicCompletionEquiv,
    proj_reduce _ _ hg]

/-- A polynomial goes to its image in the adic completion. -/
@[simp]
theorem toAdicCompletion_fromPoly (hf : f ∈ cycloIndex R S) (p : R[X]) :
    toAdicCompletion hf (fromPoly R S p) = AdicCompletion.of _ _ p := by
  rw [toAdicCompletion, AlgHom.comp_apply, reduce_fromPoly, AlgEquiv.toAlgHom_apply,
    powAdicCompletionEquiv_fromPoly]

/-- Restricting to a smaller set of orders over which `f` is still an index does not change the
image in the `(f)`-adic completion. -/
theorem toAdicCompletion_restrict (hTS : T ⊆ S) (hf : f ∈ cycloIndex R T)
    (x : CycloCompletion R S) :
    toAdicCompletion hf (restrict R hTS x) = toAdicCompletion (cycloIndex_mono hTS hf) x :=
  AdicCompletion.ext_evalₐ fun k ↦ by
    rw [evalₐ_toAdicCompletion hf (g := ⟨f ^ k, pow_mem hf k⟩) dvd_rfl,
      evalₐ_toAdicCompletion _ (g := ⟨f ^ k, pow_mem (cycloIndex_mono hTS hf) k⟩) dvd_rfl,
      proj_mk_restrict]

/-- For indices `f ∣ g`, the map from the `(g)`-adic to the `(f)`-adic completion of `R[q]` induced
by the identity sends the image of `x` at `g` to its image at `f`. -/
theorem mapₐ_id_toAdicCompletion {g : R[X]} (hf : f ∈ cycloIndex R S) (hg : g ∈ cycloIndex R S)
    (hle : Ideal.span {g} ≤ (Ideal.span {f}).comap (AlgHom.id R R[X])) (x : CycloCompletion R S) :
    AdicCompletion.mapₐ (AlgHom.id R R[X]) hle (toAdicCompletion hg x) = toAdicCompletion hf x :=
  AdicCompletion.ext_evalₐ fun k ↦ by
    have hfg : f ∣ g := by rwa [Ideal.comap_idₐ, Ideal.span_singleton_le_span_singleton] at hle
    -- Both residues are read off the residue of `x` modulo `g ^ k`.
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective
      (proj (⟨g ^ k, pow_mem hg k⟩ : cycloIndex R S) x)
    simp [AdicCompletion.evalₐ_mapₐ,
      evalₐ_toAdicCompletion hf (g := ⟨g ^ k, pow_mem hg k⟩) (pow_dvd_pow_of_dvd hfg k),
      evalₐ_toAdicCompletion hg (g := ⟨g ^ k, pow_mem hg k⟩) dvd_rfl, ← hp]

/-- The map to the adic completion is continuous for the adic topology of the extended ideal. -/
theorem continuous_toAdicCompletion (hf : f ∈ cycloIndex R S) :
    @Continuous _ _ _
      ((Ideal.span {f}).map (algebraMap R[X] (AdicCompletion (Ideal.span {f}) R[X]))).adicTopology
      (toAdicCompletion hf) := by
  let _ : TopologicalSpace (AdicCompletion (Ideal.span {f}) R[X]) :=
    ((Ideal.span {f}).map (algebraMap R[X] (AdicCompletion (Ideal.span {f}) R[X]))).adicTopology
  exact (isHomeomorph_powAdicCompletionEquiv f).continuous.comp (continuous_reduce _ _)

/-- **Cyclotomic completions as adic completions.** If `f` is an index of `R[q]^S` and every index
divides a power of `f`, then `R[q]^S` is the `(f)`-adic completion of `R[q]`, by the isomorphism
extending the identity of `R[q]`. -/
noncomputable def adicCompletionEquiv (hf : f ∈ cycloIndex R S)
    (hSf : ∀ g ∈ cycloIndex R S, ∃ k, g ∣ f ^ k) :
    CycloCompletion R S ≃ₐ[R] AdicCompletion (Ideal.span {f}) R[X] :=
  (cofinalEquiv (directed_dvd_pow f) (fun k ↦ ⟨f ^ k, pow_mem hf k, dvd_rfl⟩)
    hSf).toAlgEquiv.trans (powAdicCompletionEquiv R f)

/-- The isomorphism with the adic completion is the map to the adic completion. -/
theorem adicCompletionEquiv_apply (hf : f ∈ cycloIndex R S)
    (hSf : ∀ g ∈ cycloIndex R S, ∃ k, g ∣ f ^ k) (x : CycloCompletion R S) :
    adicCompletionEquiv hf hSf x = toAdicCompletion hf x := by
  -- The cofinal equivalence applies the reduction to the powers of `f`.
  rw [adicCompletionEquiv, toAdicCompletion, AlgEquiv.trans_apply, AlgHom.comp_apply,
    AlgEquiv.toAlgHom_apply, ContinuousAlgEquiv.coe_toAlgEquiv, CycloCompletion.cofinalEquiv_apply]

/-- The reconstruction equation: the residue modulo an index `g` dividing `f ^ k` of the element
corresponding to an adic element is its residue modulo `(f) ^ k`, reduced modulo `g`. -/
theorem proj_adicCompletionEquiv_symm (hf : f ∈ cycloIndex R S)
    (hSf : ∀ g ∈ cycloIndex R S, ∃ k, g ∣ f ^ k) {g : cycloIndex R S} {k : ℕ}
    (hgk : (g : R[X]) ∣ f ^ k) (z : AdicCompletion (Ideal.span {f}) R[X]) :
    proj g ((adicCompletionEquiv hf hSf).symm z) =
      AdjoinRoot.algHomOfDvd R (f ^ k) (g : R[X]) hgk
        ((powQuotEquiv f k).symm (AdicCompletion.evalₐ _ k z)) := by
  rw [adicCompletionEquiv, AlgEquiv.symm_trans_apply, ← ContinuousAlgEquiv.symm_toAlgEquiv,
    ContinuousAlgEquiv.coe_toAlgEquiv, proj_cofinalEquiv_symm _ _ _ hgk,
    proj_powAdicCompletionEquiv_symm]

/-- The isomorphism with the adic completion extends the identity of `R[q]`. -/
@[simp]
theorem adicCompletionEquiv_fromPoly (hf : f ∈ cycloIndex R S)
    (hSf : ∀ g ∈ cycloIndex R S, ∃ k, g ∣ f ^ k) (p : R[X]) :
    adicCompletionEquiv hf hSf (fromPoly R S p) = AdicCompletion.of _ _ p := by
  rw [adicCompletionEquiv_apply, toAdicCompletion_fromPoly]

/-- The inverse of the isomorphism with the adic completion sends the image of a polynomial to its
image in `R[q]^S`. -/
@[simp]
theorem adicCompletionEquiv_symm_of (hf : f ∈ cycloIndex R S)
    (hSf : ∀ g ∈ cycloIndex R S, ∃ k, g ∣ f ^ k) (p : R[X]) :
    (adicCompletionEquiv hf hSf).symm (AdicCompletion.of _ _ p) = fromPoly R S p := by
  rw [AlgEquiv.symm_apply_eq, adicCompletionEquiv_fromPoly]

/-- The isomorphism with the adic completion is a homeomorphism for the adic topology of the
extended ideal. -/
theorem isHomeomorph_adicCompletionEquiv (hf : f ∈ cycloIndex R S)
    (hSf : ∀ g ∈ cycloIndex R S, ∃ k, g ∣ f ^ k) :
    @IsHomeomorph _ _ _
      ((Ideal.span {f}).map (algebraMap R[X] (AdicCompletion (Ideal.span {f}) R[X]))).adicTopology
      (adicCompletionEquiv hf hSf) := by
  let _ : TopologicalSpace (AdicCompletion (Ideal.span {f}) R[X]) :=
    ((Ideal.span {f}).map (algebraMap R[X] (AdicCompletion (Ideal.span {f}) R[X]))).adicTopology
  rw [adicCompletionEquiv, AlgEquiv.coe_trans]
  exact (isHomeomorph_powAdicCompletionEquiv f).comp
    (cofinalEquiv (directed_dvd_pow f) (fun k ↦ ⟨f ^ k, pow_mem hf k, dvd_rfl⟩)
      hSf).toHomeomorph.isHomeomorph

variable (R) in
/-- **The divisor-set adic equivalence.** For a positive `m`, the completion of `R[q]` at the
divisors of `m` is the `(q ^ m - 1)`-adic completion of `R[q]`. -/
noncomputable def divisorsAdicEquiv {m : ℕ} (hm : 0 < m) :
    CycloCompletion R (m.divisors : Set ℕ) ≃ₐ[R]
      AdicCompletion (Ideal.span {(X ^ m - 1 : R[X])}) R[X] :=
  adicCompletionEquiv (X_pow_sub_one_mem_cycloIndex hm subset_rfl)
    fun _ ↦ exists_dvd_X_pow_sub_one_pow fun _ ↦ Nat.dvd_of_mem_divisors

/-- The divisor-set adic equivalence is the map to the `(q ^ m - 1)`-adic completion. -/
theorem divisorsAdicEquiv_apply {m : ℕ} (hm : 0 < m) (x : CycloCompletion R (m.divisors : Set ℕ)) :
    divisorsAdicEquiv R hm x = toAdicCompletion (X_pow_sub_one_mem_cycloIndex hm subset_rfl) x := by
  rw [divisorsAdicEquiv, adicCompletionEquiv_apply]

/-- The reconstruction equation of the divisor-set adic equivalence: the residue modulo an index `g`
dividing `(q ^ m - 1) ^ k` of the element corresponding to an adic element is its residue modulo
`(q ^ m - 1) ^ k`, reduced modulo `g`. -/
theorem proj_divisorsAdicEquiv_symm {m : ℕ} (hm : 0 < m)
    {g : cycloIndex R (m.divisors : Set ℕ)} {k : ℕ} (hgk : (g : R[X]) ∣ (X ^ m - 1) ^ k)
    (z : AdicCompletion (Ideal.span {(X ^ m - 1 : R[X])}) R[X]) :
    proj g ((divisorsAdicEquiv R hm).symm z) =
      AdjoinRoot.algHomOfDvd R ((X ^ m - 1) ^ k) (g : R[X]) hgk
        ((powQuotEquiv (X ^ m - 1) k).symm (AdicCompletion.evalₐ _ k z)) := by
  rw [divisorsAdicEquiv]
  exact proj_adicCompletionEquiv_symm _ _ hgk z

/-- The divisor-set adic equivalence extends the identity of `R[q]`. -/
@[simp]
theorem divisorsAdicEquiv_fromPoly {m : ℕ} (hm : 0 < m) (p : R[X]) :
    divisorsAdicEquiv R hm (fromPoly R _ p) = AdicCompletion.of _ _ p := by
  rw [divisorsAdicEquiv_apply, toAdicCompletion_fromPoly]

/-- The inverse of the divisor-set adic equivalence sends the image of a polynomial to its image in
the completion at the divisors of `m`. -/
@[simp]
theorem divisorsAdicEquiv_symm_of {m : ℕ} (hm : 0 < m) (p : R[X]) :
    (divisorsAdicEquiv R hm).symm (AdicCompletion.of _ _ p) = fromPoly R _ p := by
  rw [AlgEquiv.symm_apply_eq, divisorsAdicEquiv_fromPoly]

/-- The divisor-set adic equivalence is a homeomorphism for the adic topology of the extended
ideal. -/
theorem isHomeomorph_divisorsAdicEquiv {m : ℕ} (hm : 0 < m) :
    @IsHomeomorph _ _ _
      ((Ideal.span {(X ^ m - 1 : R[X])}).map
        (algebraMap R[X] (AdicCompletion (Ideal.span {(X ^ m - 1 : R[X])}) R[X]))).adicTopology
      (divisorsAdicEquiv R hm) := by
  rw [divisorsAdicEquiv]
  exact isHomeomorph_adicCompletionEquiv _ _

end AdicCompletion

/-! ### The transitions between the order-adic completions -/

section Transition

variable (R : Type*) [CommRing R]

/-- For `m ∣ n`, the transition from the `(q ^ n - 1)`-adic to the `(q ^ m - 1)`-adic completion
of `R[q]`, induced by the identity of `R[q]`, as `q ^ m - 1` divides `q ^ n - 1`. -/
noncomputable def orderAdicTransition {m n : ℕ} (h : m ∣ n) :
    AdicCompletion (Ideal.span {(X ^ n - 1 : R[X])}) R[X] →ₐ[R]
      AdicCompletion (Ideal.span {(X ^ m - 1 : R[X])}) R[X] :=
  AdicCompletion.mapₐ (AlgHom.id R R[X]) <| by
    rw [Ideal.comap_idₐ, Ideal.span_singleton_le_span_singleton]
    exact dvd_pow_sub_one_of_dvd h

variable {R} {l m n : ℕ}

/-- The polynomial equation of the transition. -/
@[simp]
theorem orderAdicTransition_of (h : m ∣ n) (p : R[X]) :
    orderAdicTransition R h (AdicCompletion.of _ _ p) = AdicCompletion.of _ _ p :=
  AdicCompletion.mapₐ_of _ _ p

/-- The coordinate equation of the transition: modulo `(q ^ m - 1) ^ k`, the image of `z` is the
residue of `z` modulo `(q ^ n - 1) ^ k`, reduced modulo `(q ^ m - 1) ^ k`. -/
theorem evalₐ_orderAdicTransition (h : m ∣ n) (k : ℕ)
    (z : AdicCompletion (Ideal.span {(X ^ n - 1 : R[X])}) R[X]) :
    AdicCompletion.evalₐ _ k (orderAdicTransition R h z) =
      Ideal.Quotient.factorₐ R (Ideal.pow_right_mono
        (Ideal.span_singleton_le_span_singleton.2 (dvd_pow_sub_one_of_dvd h)) k)
        (AdicCompletion.evalₐ _ k z) := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ k z)
  simp [orderAdicTransition, AdicCompletion.evalₐ_mapₐ, ← hp]

/-- The transition for equal orders is the identity. -/
@[simp]
theorem orderAdicTransition_self (m : ℕ) :
    orderAdicTransition R (dvd_refl m) = AlgHom.id R _ :=
  AdicCompletion.mapₐ_id _

/-- Transitions compose. -/
theorem orderAdicTransition_comp (hlm : l ∣ m) (hmn : m ∣ n) :
    (orderAdicTransition R hlm).comp (orderAdicTransition R hmn) =
      orderAdicTransition R (hlm.trans hmn) :=
  AdicCompletion.mapₐ_comp _ _ _ _

/-- The transitions are continuous for the adic topologies of the extended ideals. -/
theorem continuous_orderAdicTransition (h : m ∣ n) :
    @Continuous _ _
      ((Ideal.span {(X ^ n - 1 : R[X])}).map
        (algebraMap R[X] (AdicCompletion (Ideal.span {(X ^ n - 1 : R[X])}) R[X]))).adicTopology
      ((Ideal.span {(X ^ m - 1 : R[X])}).map
        (algebraMap R[X] (AdicCompletion (Ideal.span {(X ^ m - 1 : R[X])}) R[X]))).adicTopology
      (orderAdicTransition R h) := by
  rw [orderAdicTransition]
  exact AdicCompletion.continuous_mapₐ _ _

/-- The image of `x` in the `(q ^ n - 1)`-adic completion goes to its image in the
`(q ^ m - 1)`-adic completion. -/
theorem orderAdicTransition_toAdicCompletion {S : Set ℕ} (h : m ∣ n)
    (hm : (X ^ m - 1 : R[X]) ∈ cycloIndex R S) (hn : (X ^ n - 1 : R[X]) ∈ cycloIndex R S)
    (x : CycloCompletion R S) :
    orderAdicTransition R h (toAdicCompletion hn x) = toAdicCompletion hm x := by
  rw [orderAdicTransition]
  exact mapₐ_id_toAdicCompletion hm hn _ x

/-- **Order restriction in the divisor-set presentation.** For `m ∣ n`, the transition from the
`(q ^ n - 1)`-adic to the `(q ^ m - 1)`-adic completion is the restriction from the divisors of `n`
to those of `m`. -/
theorem orderAdicTransition_divisorsAdicEquiv (h : m ∣ n) (hn : 0 < n)
    (z : CycloCompletion R (n.divisors : Set ℕ)) :
    orderAdicTransition R h (divisorsAdicEquiv R hn z) =
      divisorsAdicEquiv R (Nat.pos_of_dvd_of_pos h hn)
        (restrict R (Finset.coe_subset.2 (Nat.divisors_subset_of_dvd hn.ne' h)) z) := by
  rw [divisorsAdicEquiv_apply, divisorsAdicEquiv_apply, toAdicCompletion_restrict,
    orderAdicTransition_toAdicCompletion]

end Transition

/-! ### The order-adic limit -/

section Limit

variable (R : Type*) [CommRing R]

/-- The compatible families in the product of the `(q ^ m - 1)`-adic completions of `R[q]` over the
positive orders `m`: those `x` with `orderAdicTransition R h (x n) = x m` whenever `m ∣ n`, that
is, the intersection of the equalizers of these pairs of algebra maps. -/
noncomputable def orderAdicCompatSubalgebra :
    Subalgebra R (∀ m : ℕ+, AdicCompletion (Ideal.span {(X ^ (m : ℕ) - 1 : R[X])}) R[X]) :=
  ⨅ (m : ℕ+) (n : ℕ+) (h : (m : ℕ) ∣ n),
    AlgHom.equalizer ((orderAdicTransition R h).comp (Pi.evalAlgHom R _ n)) (Pi.evalAlgHom R _ m)

variable {R} in
/-- A family lies in the order-adic limit exactly when, whenever `m ∣ n`, the transition maps its
coordinate at `n` to its coordinate at `m`. -/
@[simp]
theorem mem_orderAdicCompatSubalgebra
    {x : ∀ m : ℕ+, AdicCompletion (Ideal.span {(X ^ (m : ℕ) - 1 : R[X])}) R[X]} :
    x ∈ orderAdicCompatSubalgebra R ↔
      ∀ (m n : ℕ+) (h : (m : ℕ) ∣ n), orderAdicTransition R h (x n) = x m := by
  simp only [orderAdicCompatSubalgebra, Algebra.mem_iInf, AlgHom.mem_equalizer,
    AlgHom.comp_apply, Pi.evalAlgHom_apply]

/-- The order-adic limit `lim_m R[q]^∧_{(q ^ m - 1)}` over the positive orders `m` ordered by
divisibility, realised as the algebra of compatible families, with the topology induced from the
adic topologies of the factors. -/
abbrev OrderAdicLimit := ↥(orderAdicCompatSubalgebra R)

namespace OrderAdicLimit

variable {R}

/-- The coordinate of the order-adic limit at a positive order `m`. -/
noncomputable def proj (m : ℕ+) :
    OrderAdicLimit R →ₐ[R] AdicCompletion (Ideal.span {(X ^ (m : ℕ) - 1 : R[X])}) R[X] :=
  (Pi.evalAlgHom R
      (fun m : ℕ+ ↦ AdicCompletion (Ideal.span {(X ^ (m : ℕ) - 1 : R[X])}) R[X]) m).comp
    (orderAdicCompatSubalgebra R).val

/-- The coordinate at `m` is the `m`-th member of the underlying family. -/
theorem proj_apply (m : ℕ+) (y : OrderAdicLimit R) :
    proj m y =
      (y : ∀ m : ℕ+, AdicCompletion (Ideal.span {(X ^ (m : ℕ) - 1 : R[X])}) R[X]) m := by
  simp [proj]

/-- The transition equation: for `m ∣ n`, the transition maps the coordinate at `n` to the one at
`m`. -/
@[simp]
theorem orderAdicTransition_proj {m n : ℕ+} (h : (m : ℕ) ∣ n) (y : OrderAdicLimit R) :
    orderAdicTransition R h (proj n y) = proj m y := by
  rw [proj_apply, proj_apply]
  exact mem_orderAdicCompatSubalgebra.mp y.property m n h

/-- An element of the order-adic limit is determined by its coordinates. -/
@[ext]
theorem ext {y z : OrderAdicLimit R} (h : ∀ m, proj m y = proj m z) : y = z := by
  refine Subtype.ext (funext fun m ↦ ?_)
  rw [← proj_apply, ← proj_apply, h]

section lift

variable {A : Type*} [Semiring A] [Algebra R A]
  {φ : ∀ m : ℕ+, A →ₐ[R] AdicCompletion (Ideal.span {(X ^ (m : ℕ) - 1 : R[X])}) R[X]}

/-- The universal property of the order-adic limit: algebra maps from `A` to the
`(q ^ m - 1)`-adic completions that are compatible with the transitions induce an algebra map into
the limit. -/
noncomputable def lift
    (φ : ∀ m : ℕ+, A →ₐ[R] AdicCompletion (Ideal.span {(X ^ (m : ℕ) - 1 : R[X])}) R[X])
    (hφ : ∀ (m n : ℕ+) (h : (m : ℕ) ∣ n), (orderAdicTransition R h).comp (φ n) = φ m) :
    A →ₐ[R] OrderAdicLimit R :=
  (AlgHom.pi φ).codRestrict _ fun a ↦
    mem_orderAdicCompatSubalgebra.mpr fun m n h ↦ DFunLike.congr_fun (hφ m n h) a

/-- The coordinate at `m` of the induced map is `φ m`. -/
@[simp]
theorem proj_lift (hφ) (m : ℕ+) (a : A) : proj m (lift φ hφ a) = φ m a := by
  simp [proj_apply, lift]

theorem proj_comp_lift (hφ) (m : ℕ+) : (proj m).comp (lift φ hφ) = φ m :=
  AlgHom.ext (proj_lift hφ m)

/-- Two algebra maps into the order-adic limit agree when all their coordinates agree. -/
theorem algHom_ext {ψ₁ ψ₂ : A →ₐ[R] OrderAdicLimit R}
    (hψ : ∀ m, (proj m).comp ψ₁ = (proj m).comp ψ₂) : ψ₁ = ψ₂ :=
  AlgHom.ext fun a ↦ ext fun m ↦ DFunLike.congr_fun (hψ m) a

/-- The induced map is the only algebra map with the given coordinates. -/
theorem lift_unique (hφ) (ψ : A →ₐ[R] OrderAdicLimit R) (hψ : ∀ m, (proj m).comp ψ = φ m) :
    ψ = lift φ hφ :=
  algHom_ext fun m ↦ by rw [hψ, proj_comp_lift]

end lift

variable (R) in
/-- The images of a polynomial in all the order-adic completions form a compatible family. -/
noncomputable def fromPoly : R[X] →ₐ[R] OrderAdicLimit R :=
  lift (fun m ↦ (Algebra.ofId R[X]
      (AdicCompletion (Ideal.span {(X ^ (m : ℕ) - 1 : R[X])}) R[X])).restrictScalars R)
    fun _ _ _ ↦ AlgHom.ext fun _ ↦ by simp [AdicCompletion.algebraMap_apply]

/-- The coordinates of the image of a polynomial are its images in the adic completions. -/
@[simp]
theorem proj_fromPoly (m : ℕ+) (p : R[X]) : proj m (fromPoly R p) = AdicCompletion.of _ _ p := by
  simp [fromPoly, AdicCompletion.algebraMap_apply]

/-- The topology of the order-adic limit, induced from the adic topologies of the coordinates. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (OrderAdicLimit R) :=
  ⨅ m : ℕ+, TopologicalSpace.induced (proj m)
    ((Ideal.span {(X ^ (m : ℕ) - 1 : R[X])}).map (algebraMap R[X]
      (AdicCompletion (Ideal.span {(X ^ (m : ℕ) - 1 : R[X])}) R[X]))).adicTopology

/-- A map into the order-adic limit is continuous exactly when all its coordinates are. -/
theorem continuous_iff {Y : Type*} [TopologicalSpace Y] {g : Y → OrderAdicLimit R} :
    Continuous g ↔ ∀ m : ℕ+, @Continuous _ _ _
      ((Ideal.span {(X ^ (m : ℕ) - 1 : R[X])}).map (algebraMap R[X]
        (AdicCompletion (Ideal.span {(X ^ (m : ℕ) - 1 : R[X])}) R[X]))).adicTopology
      (proj m ∘ g) :=
  continuous_iInf_rng.trans <| forall_congr' fun _ ↦ continuous_induced_rng

/-- The coordinates are continuous for the adic topologies of the extended ideals. -/
theorem continuous_proj (m : ℕ+) :
    @Continuous _ _ _
      ((Ideal.span {(X ^ (m : ℕ) - 1 : R[X])}).map (algebraMap R[X]
        (AdicCompletion (Ideal.span {(X ^ (m : ℕ) - 1 : R[X])}) R[X]))).adicTopology
      (proj m (R := R)) :=
  continuous_iff.mp continuous_id m

/-- Restricting the element of the completion at the divisors of `n` corresponding to the
coordinate at `n` to the divisors of `m ∣ n` gives the element corresponding to the coordinate at
`m`. -/
theorem restrict_divisorsAdicEquiv_symm_proj {m n : ℕ+} (h : (m : ℕ) ∣ n)
    (y : OrderAdicLimit R) :
    restrict R (Finset.coe_subset.2 (Nat.divisors_subset_of_dvd n.ne_zero h))
        ((divisorsAdicEquiv R n.pos).symm (proj n y)) =
      (divisorsAdicEquiv R m.pos).symm (proj m y) := by
  rw [AlgEquiv.eq_symm_apply, ← orderAdicTransition_divisorsAdicEquiv h n.pos,
    AlgEquiv.apply_symm_apply, orderAdicTransition_proj]

/-- The residue modulo an index `f` read off the coordinate at `m`, through the divisor-set
equivalence, does not depend on the order `m` over whose divisors `f` is an index. -/
theorem proj_divisorsAdicEquiv_symm_eq {m n : ℕ+} {f : R[X]}
    (hm : f ∈ cycloIndex R ((m : ℕ).divisors : Set ℕ))
    (hn : f ∈ cycloIndex R ((n : ℕ).divisors : Set ℕ)) (y : OrderAdicLimit R) :
    PolyFamilyLimit.proj ⟨f, hm⟩ ((divisorsAdicEquiv R m.pos).symm (proj m y)) =
      PolyFamilyLimit.proj ⟨f, hn⟩ ((divisorsAdicEquiv R n.pos).symm (proj n y)) := by
  rw [← restrict_divisorsAdicEquiv_symm_proj (n := m * n) (PNat.dvd_iff.mp (dvd_mul_right m n)) y,
    ← restrict_divisorsAdicEquiv_symm_proj (n := m * n) (PNat.dvd_iff.mp (dvd_mul_left n m)) y,
    proj_mk_restrict, proj_mk_restrict]

end OrderAdicLimit

end Limit

/-! ### The order-adic presentation of the full completion -/

section Equiv

variable {R : Type*} [CommRing R]

/-- The images of an element of the full completion in the adic completions at the positive
orders. -/
private noncomputable def toOrderAdicLimit :
    CycloCompletion R {n | 0 < n} →ₐ[R] OrderAdicLimit R :=
  OrderAdicLimit.lift
    (fun m ↦ toAdicCompletion
      (X_pow_sub_one_mem_cycloIndex m.pos (Nat.coe_divisors_subset_setOf_pos _)))
    fun m n h ↦ AlgHom.ext (orderAdicTransition_toAdicCompletion h
      (X_pow_sub_one_mem_cycloIndex m.pos (Nat.coe_divisors_subset_setOf_pos _))
      (X_pow_sub_one_mem_cycloIndex n.pos (Nat.coe_divisors_subset_setOf_pos _)))

private theorem proj_toOrderAdicLimit (m : ℕ+) (x : CycloCompletion R {n | 0 < n}) :
    OrderAdicLimit.proj m (toOrderAdicLimit x) =
      divisorsAdicEquiv R m.pos (restrict R (Nat.coe_divisors_subset_setOf_pos _) x) := by
  rw [divisorsAdicEquiv_apply, toAdicCompletion_restrict, toOrderAdicLimit,
    OrderAdicLimit.proj_lift]

/-- Every index of the full completion is an index over the divisors of a positive order. -/
private theorem exists_mem_cycloIndex_divisors (f : cycloIndex R {n | 0 < n}) :
    ∃ m : ℕ+, (f : R[X]) ∈ cycloIndex R ((m : ℕ).divisors : Set ℕ) := by
  obtain ⟨U, hU, hUf, hf⟩ := exists_finite_subset_mem_cycloIndex f.property
  have hpos : 0 < ∏ u ∈ hUf.toFinset, u :=
    Finset.prod_pos fun u hu ↦ hU (hUf.mem_toFinset.1 hu)
  refine ⟨⟨_, hpos⟩, cycloIndex_mono (fun u hu ↦ ?_) hf⟩
  exact Nat.mem_divisors.2 ⟨Finset.dvd_prod_of_mem _ (hUf.mem_toFinset.2 hu), hpos.ne'⟩

/-- A positive order over whose divisors the index `f` is defined. -/
private noncomputable def indexOrder (f : cycloIndex R {n | 0 < n}) : ℕ+ :=
  (exists_mem_cycloIndex_divisors f).choose

private theorem mem_cycloIndex_indexOrder (f : cycloIndex R {n | 0 < n}) :
    (f : R[X]) ∈ cycloIndex R (((indexOrder f : ℕ+) : ℕ).divisors : Set ℕ) :=
  (exists_mem_cycloIndex_divisors f).choose_spec

/-- The residue modulo `f`, read off the coordinate at an order over whose divisors `f` is an
index. -/
private noncomputable def projIndexOrder (f : cycloIndex R {n | 0 < n}) :
    OrderAdicLimit R →ₐ[R] AdjoinRoot (f : R[X]) :=
  (PolyFamilyLimit.proj
      (g := fun f : cycloIndex R (((indexOrder f : ℕ+) : ℕ).divisors : Set ℕ) ↦ (f : R[X]))
      ⟨f, mem_cycloIndex_indexOrder f⟩).comp
    ((divisorsAdicEquiv R (indexOrder f).pos).symm.toAlgHom.comp
      (OrderAdicLimit.proj (indexOrder f)))

/-- The element of the full completion whose residue modulo each index is read off a coordinate. -/
private noncomputable def ofOrderAdicLimit :
    OrderAdicLimit R →ₐ[R] CycloCompletion R {n | 0 < n} :=
  liftCompatAlgHom projIndexOrder fun f g hfg ↦ AlgHom.ext fun y ↦ by
    -- Read both residues off the coordinate at the product of the two chosen orders.
    have hf : (f : R[X]) ∈ cycloIndex R
        (((indexOrder f * indexOrder g : ℕ+) : ℕ).divisors : Set ℕ) :=
      mem_cycloIndex_divisors_of_dvd (dvd_mul_right (indexOrder f : ℕ) _)
        (indexOrder f * indexOrder g).ne_zero (mem_cycloIndex_indexOrder f)
    have hg : (g : R[X]) ∈ cycloIndex R
        (((indexOrder f * indexOrder g : ℕ+) : ℕ).divisors : Set ℕ) :=
      mem_cycloIndex_divisors_of_dvd (dvd_mul_left (indexOrder g : ℕ) _)
        (indexOrder f * indexOrder g).ne_zero (mem_cycloIndex_indexOrder g)
    simp only [projIndexOrder, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
    rw [OrderAdicLimit.proj_divisorsAdicEquiv_symm_eq _ hg y,
      OrderAdicLimit.proj_divisorsAdicEquiv_symm_eq _ hf y]
    exact algHomOfDvd_proj
      (g := fun f : cycloIndex R (((indexOrder f * indexOrder g : ℕ+) : ℕ).divisors : Set ℕ) ↦
        (f : R[X])) (i := ⟨(f : R[X]), hf⟩) (j := ⟨(g : R[X]), hg⟩) hfg _

private theorem proj_ofOrderAdicLimit (f : cycloIndex R {n | 0 < n}) {m : ℕ+}
    (hf : (f : R[X]) ∈ cycloIndex R ((m : ℕ).divisors : Set ℕ)) (y : OrderAdicLimit R) :
    proj f (ofOrderAdicLimit y) =
      PolyFamilyLimit.proj ⟨f, hf⟩
        ((divisorsAdicEquiv R m.pos).symm (OrderAdicLimit.proj m y)) := by
  rw [ofOrderAdicLimit, proj_liftCompatAlgHom, projIndexOrder, AlgHom.comp_apply,
    AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
  exact OrderAdicLimit.proj_divisorsAdicEquiv_symm_eq _ hf y

private theorem restrict_ofOrderAdicLimit (m : ℕ+) (y : OrderAdicLimit R) :
    restrict R (Nat.coe_divisors_subset_setOf_pos _) (ofOrderAdicLimit y) =
      (divisorsAdicEquiv R m.pos).symm (OrderAdicLimit.proj m y) :=
  ext fun ⟨f, hf⟩ ↦ by
    rw [proj_mk_restrict, proj_ofOrderAdicLimit ⟨f, _⟩ hf]

private theorem continuous_toOrderAdicLimit : Continuous (toOrderAdicLimit (R := R)) :=
  OrderAdicLimit.continuous_iff.mpr fun m ↦ by
    convert continuous_toAdicCompletion (R := R)
      (X_pow_sub_one_mem_cycloIndex m.pos (Nat.coe_divisors_subset_setOf_pos _)) using 1
    exact funext fun x ↦ by
      rw [Function.comp_apply, proj_toOrderAdicLimit, divisorsAdicEquiv_apply,
        toAdicCompletion_restrict]

private theorem continuous_ofOrderAdicLimit : Continuous (ofOrderAdicLimit (R := R)) :=
  PolyFamilyLimit.continuous_iff.mpr fun f ↦ by
    let I : Ideal R[X] := Ideal.span {X ^ ((indexOrder f : ℕ+) : ℕ) - 1}
    let _ : TopologicalSpace (AdicCompletion I R[X]) :=
      (I.map (algebraMap R[X] (AdicCompletion I R[X]))).adicTopology
    have hsymm : Continuous (divisorsAdicEquiv R (indexOrder f).pos).symm :=
      ((divisorsAdicEquiv R (indexOrder f).pos).toEquiv.isHomeomorph_symm_iff.mpr
        (isHomeomorph_divisorsAdicEquiv _)).continuous
    convert (isLocallyConstant_proj ⟨(f : R[X]), mem_cycloIndex_indexOrder f⟩).comp_continuous
      (hsymm.comp (OrderAdicLimit.continuous_proj (indexOrder f))) using 1
    exact funext fun y ↦ proj_ofOrderAdicLimit f _ y

variable (R) in
/-- **The order-adic presentation.** Habiro's full cyclotomic completion `R[q]^{n > 0}` is the
limit of the `(q ^ m - 1)`-adic completions of `R[q]` over the positive orders `m` ordered by
divisibility, as topological `R`-algebras: an element goes to its images in these completions. -/
noncomputable def orderAdicEquiv : CycloCompletion R {n | 0 < n} ≃A[R] OrderAdicLimit R where
  toAlgEquiv := AlgEquiv.ofAlgHom toOrderAdicLimit ofOrderAdicLimit
    (AlgHom.ext fun y ↦ OrderAdicLimit.ext fun m ↦ by
      rw [AlgHom.comp_apply, proj_toOrderAdicLimit, restrict_ofOrderAdicLimit,
        AlgEquiv.apply_symm_apply, AlgHom.id_apply])
    (AlgHom.ext fun x ↦ ext fun ⟨f, hf⟩ ↦ by
      rw [AlgHom.comp_apply, proj_ofOrderAdicLimit ⟨f, hf⟩ (mem_cycloIndex_indexOrder _),
        proj_toOrderAdicLimit, AlgEquiv.symm_apply_apply, proj_mk_restrict, AlgHom.id_apply])
  continuous_toFun := continuous_toOrderAdicLimit
  continuous_invFun := continuous_ofOrderAdicLimit

-- `AlgEquiv.ofAlgHom` applies the maps it is built from, so the comparison applies
-- `toOrderAdicLimit` by definition.
private theorem orderAdicEquiv_apply (x : CycloCompletion R {n | 0 < n}) :
    orderAdicEquiv R x = toOrderAdicLimit x :=
  rfl

-- Likewise, the inverse of the comparison applies `ofOrderAdicLimit` by definition.
private theorem orderAdicEquiv_symm_apply (y : OrderAdicLimit R) :
    (orderAdicEquiv R).symm y = ofOrderAdicLimit y :=
  rfl

/-- **The coordinates of the order-adic presentation.** The coordinate at `m` of an element of the
full completion is its restriction to the divisors of `m`, as an element of the
`(q ^ m - 1)`-adic completion. -/
theorem proj_orderAdicEquiv (m : ℕ+) (x : CycloCompletion R {n | 0 < n}) :
    OrderAdicLimit.proj m (orderAdicEquiv R x) =
      divisorsAdicEquiv R m.pos (restrict R (Nat.coe_divisors_subset_setOf_pos _) x) := by
  rw [orderAdicEquiv_apply, proj_toOrderAdicLimit]

/-- The order-adic presentation extends the identity of `R[q]`. -/
@[simp]
theorem orderAdicEquiv_fromPoly (p : R[X]) :
    orderAdicEquiv R (fromPoly R _ p) = OrderAdicLimit.fromPoly R p :=
  OrderAdicLimit.ext fun m ↦ by
    rw [proj_orderAdicEquiv, restrict_fromPoly, divisorsAdicEquiv_fromPoly,
      OrderAdicLimit.proj_fromPoly]

/-- The inverse of the order-adic presentation sends the compatible family of a polynomial to its
image in `R[q]^{n > 0}`. -/
@[simp]
theorem orderAdicEquiv_symm_fromPoly (p : R[X]) :
    (orderAdicEquiv R).symm (OrderAdicLimit.fromPoly R p) = fromPoly R _ p := by
  rw [ContinuousAlgEquiv.symm_apply_eq, orderAdicEquiv_fromPoly]

/-- **The reconstruction equation.** The residue modulo an index `f` of the element of the full
completion corresponding to a compatible family is read off the coordinate at any positive order
`m` over whose divisors `f` is an index. -/
theorem proj_orderAdicEquiv_symm (f : cycloIndex R {n | 0 < n}) {m : ℕ+}
    (hf : (f : R[X]) ∈ cycloIndex R ((m : ℕ).divisors : Set ℕ)) (y : OrderAdicLimit R) :
    proj f ((orderAdicEquiv R).symm y) =
      PolyFamilyLimit.proj ⟨f, hf⟩
        ((divisorsAdicEquiv R m.pos).symm (OrderAdicLimit.proj m y)) := by
  rw [orderAdicEquiv_symm_apply, proj_ofOrderAdicLimit f hf y]

/-- Restricting the element corresponding to a compatible family to the divisors of `m` recovers
the coordinate at `m`. -/
theorem restrict_orderAdicEquiv_symm (m : ℕ+) (y : OrderAdicLimit R) :
    restrict R (Nat.coe_divisors_subset_setOf_pos _) ((orderAdicEquiv R).symm y) =
      (divisorsAdicEquiv R m.pos).symm (OrderAdicLimit.proj m y) := by
  rw [orderAdicEquiv_symm_apply, restrict_ofOrderAdicLimit]

end Equiv

end CycloCompletion

end TauCeti
