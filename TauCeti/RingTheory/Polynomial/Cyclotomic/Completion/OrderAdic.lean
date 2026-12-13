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
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.FiniteSubset

/-!
# The full cyclotomic completion as a limit of adic completions

For a polynomial `f` dividing an index of the cyclotomic completion `R[q]^S`, an element of
`R[q]^S` has residues modulo all powers of `f`, so it has an image in Mathlib's `(f)`-adic
completion of `R[q]` (`TauCeti.CycloCompletion.toAdicCompletion`). For `f ∣ g` these images are
compatible with the map from the `(g)`-adic to the `(f)`-adic completion induced by the identity of
`R[q]` (`TauCeti.CycloCompletion.mapₐ_id_toAdicCompletion`). When moreover every index divides a
power of `f`, the map is an isomorphism (`TauCeti.CycloCompletion.adicCompletionEquiv`). For a
positive order `m` this applies to `f = q ^ m - 1` and the divisors of `m`, the orders of its
cyclotomic factors: the completion at the divisors of `m` is the `(q ^ m - 1)`-adic completion
(`TauCeti.CycloCompletion.divisorsAdicEquiv`).

For `m ∣ n` the identity of `R[q]` induces the transition from the `(q ^ n - 1)`-adic to the
`(q ^ m - 1)`-adic completion (`TauCeti.CycloCompletion.orderAdicTransition`). The order-adic
limit `TauCeti.CycloCompletion.OrderAdicLimit R` is the subalgebra of the product of these
completions over the positive orders cut out by the transitions, with the topology induced from the
adic topologies of the factors. Habiro's full completion `R[q]^{n > 0}` is this limit
(`TauCeti.CycloCompletion.orderAdicEquiv`). The coordinate of an element at `m` is its image in the
`(q ^ m - 1)`-adic completion, which is its restriction to the divisors of `m`. Conversely, an
element of the limit gives, at each finite set `U` of positive orders, the restriction to `U` of the
element of the completion at the divisors of the product of `U` that corresponds to its coordinate
there. These restrictions form a compatible family over the finite sets of positive orders, which
the comparison `TauCeti.CycloCompletion.finiteSubsetEquiv` of the full completion with its limit
over finite sets of orders turns into an element of the full completion: the order-adic presentation
follows that comparison, with a common multiple of finitely many orders, here their product, in the
role of a finite set of orders. The residue modulo an index `f` is read off the coordinate at any
order over whose divisors `f` is an index, and every index is one
(`TauCeti.exists_mem_cycloIndex_divisors`). The order-adic limit is a topological ring, as the
presentation identifies its topology and ring structure with those of the full completion. No
hypothesis on `R` is needed.

Coefficient change along a ring homomorphism `φ : R →+* R'` maps the `(f)`-adic completion of
`R[q]` to the `(f')`-adic completion of `R'[q]` through `Polynomial.map φ` whenever `f' ∣ f.map φ`
(`TauCeti.CycloCompletion.adicCompletionMap`), for instance for `f = f' = q ^ m - 1`. It commutes
with the maps from the cyclotomic completions and with the transitions, so it acts coordinatewise on
the order-adic limit (`TauCeti.CycloCompletion.OrderAdicLimit.map`), and the order-adic presentation
commutes with coefficient change (`TauCeti.CycloCompletion.orderAdicEquiv_map`).

## Main definitions

* `TauCeti.CycloCompletion.toAdicCompletion hf`: for `f` dividing an index of `R[q]^S`, the map
  from `R[q]^S` to the `(f)`-adic completion of `R[q]`.
* `TauCeti.CycloCompletion.adicCompletionEquiv hf hSf`: when moreover every index divides a power of
  `f`, the isomorphism of `R[q]^S` with the `(f)`-adic completion of `R[q]`.
* `TauCeti.CycloCompletion.divisorsAdicEquiv R hm`: the isomorphism of the completion at the
  divisors of a positive `m` with the `(q ^ m - 1)`-adic completion of `R[q]`.
* `TauCeti.CycloCompletion.orderAdicTransition R h`: for `m ∣ n`, the transition from the
  `(q ^ n - 1)`-adic to the `(q ^ m - 1)`-adic completion.
* `TauCeti.CycloCompletion.adicCompletionMap φ h`: for `f' ∣ f.map φ`, coefficient change along
  `φ : R →+* R'` from the `(f)`-adic completion of `R[q]` to the `(f')`-adic completion of `R'[q]`.
* `TauCeti.CycloCompletion.orderAdicCompatSubalgebra R` and its type
  `TauCeti.CycloCompletion.OrderAdicLimit R`: the order-adic limit, with its coordinates
  `OrderAdicLimit.proj m`, the map `OrderAdicLimit.lift φ hφ` induced by algebra maps `φ m`
  compatible with the transitions, its polynomial map `OrderAdicLimit.fromPoly`, and coefficient
  change `OrderAdicLimit.map φ`.
* `TauCeti.CycloCompletion.orderAdicEquiv R`: the comparison
  `R[q]^{n > 0} ≃A[R] OrderAdicLimit R`.
* `TauCeti.CycloCompletion.OrderAdicLimit.instIsTopologicalRing`: the order-adic limit is a
  topological ring.

## Main results

* `TauCeti.CycloCompletion.evalₐ_toAdicCompletion`,
  `TauCeti.CycloCompletion.toAdicCompletion_fromPoly`,
  `TauCeti.CycloCompletion.toAdicCompletion_restrict`,
  `TauCeti.CycloCompletion.mapₐ_id_toAdicCompletion`,
  `TauCeti.CycloCompletion.continuous_toAdicCompletion`: the residues, the polynomial equation,
  order restriction, compatibility for `f ∣ g`, and continuity of the map to the adic completion.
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
* `TauCeti.CycloCompletion.orderAdicTransition_def`,
  `TauCeti.CycloCompletion.orderAdicTransition_of`,
  `TauCeti.CycloCompletion.evalₐ_orderAdicTransition`,
  `TauCeti.CycloCompletion.orderAdicTransition_self`,
  `TauCeti.CycloCompletion.orderAdicTransition_comp`,
  `TauCeti.CycloCompletion.continuous_orderAdicTransition`: the transition as the map of
  completions induced by the identity, its polynomial equation, residues, identity, composition and
  continuity.
* `TauCeti.CycloCompletion.orderAdicTransition_toAdicCompletion`: for `m ∣ n`, the transition sends
  the image at `q ^ n - 1` to the image at `q ^ m - 1`.
* `TauCeti.CycloCompletion.orderAdicTransition_divisorsAdicEquiv`: for `m ∣ n` with `0 < n`, the
  transition corresponds to the restriction from the divisors of `n` to those of `m`.
* `TauCeti.CycloCompletion.adicCompletionMap_of`,
  `TauCeti.CycloCompletion.evalₐ_adicCompletionMap`,
  `TauCeti.CycloCompletion.continuous_adicCompletionMap`,
  `TauCeti.CycloCompletion.adicCompletionMap_id`,
  `TauCeti.CycloCompletion.adicCompletionMap_adicCompletionMap`: the polynomial equation,
  residues, continuity, identity and composition of coefficient change on the adic completions.
* `TauCeti.CycloCompletion.adicCompletionMap_toAdicCompletion`,
  `TauCeti.CycloCompletion.orderAdicTransition_adicCompletionMap`,
  `TauCeti.CycloCompletion.adicCompletionMap_divisorsAdicEquiv`: coefficient change commutes with
  the maps from the cyclotomic completions, with the transitions and with the divisor-set adic
  equivalences.
* `TauCeti.CycloCompletion.mem_orderAdicCompatSubalgebra`,
  `TauCeti.CycloCompletion.OrderAdicLimit.ext`,
  `TauCeti.CycloCompletion.OrderAdicLimit.proj_lift`,
  `TauCeti.CycloCompletion.OrderAdicLimit.proj_comp_lift`,
  `TauCeti.CycloCompletion.OrderAdicLimit.algHom_ext`,
  `TauCeti.CycloCompletion.OrderAdicLimit.lift_unique`,
  `TauCeti.CycloCompletion.OrderAdicLimit.orderAdicTransition_proj`,
  `TauCeti.CycloCompletion.OrderAdicLimit.orderAdicTransition_comp_proj`,
  `TauCeti.CycloCompletion.OrderAdicLimit.proj_fromPoly`,
  `TauCeti.CycloCompletion.OrderAdicLimit.continuous_iff`,
  `TauCeti.CycloCompletion.OrderAdicLimit.continuous_proj`: membership, extensionality, the
  universal property, the transition equation, the polynomial equation and the topology of the
  order-adic limit.
* `TauCeti.CycloCompletion.OrderAdicLimit.restrict_divisorsAdicEquiv_symm_proj`: through the
  isomorphisms with the completions at the divisor sets, the coordinates restrict to one another.
* `TauCeti.CycloCompletion.OrderAdicLimit.proj_map`,
  `TauCeti.CycloCompletion.OrderAdicLimit.continuous_map`,
  `TauCeti.CycloCompletion.OrderAdicLimit.map_fromPoly`,
  `TauCeti.CycloCompletion.OrderAdicLimit.map_id`, `TauCeti.CycloCompletion.OrderAdicLimit.map_map`:
  the coordinates, continuity, polynomial equation, identity and composition of coefficient change
  on the order-adic limit.
* `TauCeti.CycloCompletion.proj_orderAdicEquiv`, `TauCeti.CycloCompletion.orderAdicEquiv_fromPoly`,
  `TauCeti.CycloCompletion.orderAdicEquiv_symm_fromPoly`,
  `TauCeti.CycloCompletion.proj_orderAdicEquiv_symm`,
  `TauCeti.CycloCompletion.restrict_orderAdicEquiv_symm`: the coordinates of the comparison, its
  polynomial equations, and the reconstruction equations of its inverse.
* `TauCeti.CycloCompletion.orderAdicEquiv_map`: the order-adic presentation commutes with
  coefficient change.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §1, p. 1128, §3.1, pp. 1130–1131, and §4, p. 1136.
-/

public section

open Polynomial

namespace TauCeti

namespace CycloCompletion

open PolyFamilyLimit

/-! ### The image in the adic completion at an index -/

section AdicCompletion

variable {R : Type*} [CommRing R] {S T : Set ℕ} {f : R[X]}

/-- The image of `R[q]^S` in the `(f)`-adic completion of `R[q]`, for `f` dividing an index: an
element goes to the adic element with the same residues modulo the powers of `f`. -/
noncomputable def toAdicCompletion (hf : ∃ g ∈ cycloIndex R S, f ∣ g) :
    CycloCompletion R S →ₐ[R] AdicCompletion (Ideal.span {f}) R[X] :=
  (powAdicCompletionEquiv R f).toAlgHom.comp
    (reduce cycloIndex.directed_dvd fun k ↦
      let ⟨g, hg, hfg⟩ := hf
      ⟨⟨g ^ k, pow_mem hg k⟩, pow_dvd_pow_of_dvd hfg k⟩)

/-- The coordinate equation: the residue modulo `(f) ^ k` of the image of `x` is the residue of `x`
modulo any index `g` divisible by `f ^ k`, reduced modulo `f ^ k`. -/
theorem evalₐ_toAdicCompletion (hf : ∃ g ∈ cycloIndex R S, f ∣ g) {k : ℕ} {g : cycloIndex R S}
    (hg : f ^ k ∣ g) (x : CycloCompletion R S) :
    AdicCompletion.evalₐ _ k (toAdicCompletion hf x) =
      f.powQuotEquiv k (AdjoinRoot.algHomOfDvd R (g : R[X]) (f ^ k) hg (proj g x)) := by
  rw [toAdicCompletion, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, evalₐ_powAdicCompletionEquiv,
    proj_reduce _ _ hg]

/-- A polynomial goes to its image in the adic completion. -/
@[simp]
theorem toAdicCompletion_fromPoly (hf : ∃ g ∈ cycloIndex R S, f ∣ g) (p : R[X]) :
    toAdicCompletion hf (fromPoly R S p) = AdicCompletion.of _ _ p := by
  rw [toAdicCompletion, AlgHom.comp_apply, reduce_fromPoly, AlgEquiv.toAlgHom_apply,
    powAdicCompletionEquiv_fromPoly]

/-- Restricting to a smaller set of orders does not change the image in the `(f)`-adic
completion. -/
@[simp]
theorem toAdicCompletion_restrict (hTS : T ⊆ S) (hf : ∃ g ∈ cycloIndex R T, f ∣ g)
    (x : CycloCompletion R S) :
    toAdicCompletion hf (restrict R hTS x) =
      toAdicCompletion (hf.imp fun _ hg ↦ ⟨cycloIndex_mono hTS hg.1, hg.2⟩) x :=
  AdicCompletion.ext_evalₐ fun k ↦ by
    obtain ⟨g, hg, hfg⟩ := hf
    rw [evalₐ_toAdicCompletion _ (g := ⟨g ^ k, pow_mem hg k⟩) (pow_dvd_pow_of_dvd hfg k),
      evalₐ_toAdicCompletion _ (g := ⟨g ^ k, pow_mem (cycloIndex_mono hTS hg) k⟩)
        (pow_dvd_pow_of_dvd hfg k), proj_mk_restrict]

/-- For `f ∣ g` with `g` dividing an index, the map from the `(g)`-adic to the `(f)`-adic
completion of `R[q]` induced by the identity sends the image of `x` at `g` to its image at `f`. -/
theorem mapₐ_id_toAdicCompletion {g : R[X]} (hg : ∃ h ∈ cycloIndex R S, g ∣ h) (hfg : f ∣ g)
    (x : CycloCompletion R S) :
    AdicCompletion.mapₐ (AlgHom.id R R[X])
        (by rwa [AlgHom.id_toRingHom, Ideal.comap_id, Ideal.span_singleton_le_span_singleton])
        (toAdicCompletion hg x) =
      toAdicCompletion (hg.imp fun _ h ↦ ⟨h.1, hfg.trans h.2⟩) x :=
  AdicCompletion.ext_evalₐ fun k ↦ by
    obtain ⟨h, hh, hgh⟩ := hg
    -- Both residues are reductions of the residue of `x` modulo `h ^ k`.
    rw [AdicCompletion.evalₐ_mapₐ,
      evalₐ_toAdicCompletion _ (g := ⟨h ^ k, pow_mem hh k⟩) (pow_dvd_pow_of_dvd hgh k),
      evalₐ_toAdicCompletion _ (g := ⟨h ^ k, pow_mem hh k⟩) (pow_dvd_pow_of_dvd (hfg.trans hgh) k),
      ← AdjoinRoot.algHomOfDvd_algHomOfDvd (pow_dvd_pow_of_dvd hgh k) (pow_dvd_pow_of_dvd hfg k)]
    exact (powQuotEquiv_algHomOfDvd _ (fun p ↦ by simp) _).symm

/-- The map to the adic completion is continuous for the adic topology of the extended ideal. -/
theorem continuous_toAdicCompletion (hf : ∃ g ∈ cycloIndex R S, f ∣ g) :
    @Continuous _ _ _
      ((Ideal.span {f}).map (algebraMap R[X] (AdicCompletion (Ideal.span {f}) R[X]))).adicTopology
      (toAdicCompletion hf) := by
  let _ : TopologicalSpace (AdicCompletion (Ideal.span {f}) R[X]) :=
    ((Ideal.span {f}).map (algebraMap R[X] (AdicCompletion (Ideal.span {f}) R[X]))).adicTopology
  exact (isHomeomorph_powAdicCompletionEquiv f).continuous.comp (continuous_reduce _ _)

/-- **Cyclotomic completions as adic completions.** If `f` divides an index of `R[q]^S` and every
index divides a power of `f`, then `R[q]^S` is the `(f)`-adic completion of `R[q]`, by the
isomorphism extending the identity of `R[q]`. -/
noncomputable def adicCompletionEquiv (hf : ∃ g ∈ cycloIndex R S, f ∣ g)
    (hSf : ∀ g ∈ cycloIndex R S, ∃ k, g ∣ f ^ k) :
    CycloCompletion R S ≃ₐ[R] AdicCompletion (Ideal.span {f}) R[X] :=
  (cofinalEquiv (directed_dvd_pow f)
    (fun k ↦
      let ⟨g, hg, hfg⟩ := hf
      ⟨g ^ k, pow_mem hg k, pow_dvd_pow_of_dvd hfg k⟩)
    hSf).toAlgEquiv.trans (powAdicCompletionEquiv R f)

/-- The isomorphism with the adic completion is the map to the adic completion. -/
theorem adicCompletionEquiv_apply (hf : ∃ g ∈ cycloIndex R S, f ∣ g)
    (hSf : ∀ g ∈ cycloIndex R S, ∃ k, g ∣ f ^ k) (x : CycloCompletion R S) :
    adicCompletionEquiv hf hSf x = toAdicCompletion hf x :=
  AdicCompletion.ext_evalₐ fun k ↦ by
    obtain ⟨g, hg, hfg⟩ := hf
    -- Both residues modulo `(f) ^ k` are read off the residue of `x` modulo `g ^ k`.
    rw [adicCompletionEquiv, AlgEquiv.trans_apply, evalₐ_powAdicCompletionEquiv,
      ContinuousAlgEquiv.coe_toAlgEquiv,
      proj_cofinalEquiv _ _ _ (f := ⟨g ^ k, pow_mem hg k⟩) (pow_dvd_pow_of_dvd hfg k),
      evalₐ_toAdicCompletion _ (g := ⟨g ^ k, pow_mem hg k⟩) (pow_dvd_pow_of_dvd hfg k)]

/-- The reconstruction equation: the residue modulo an index `g` dividing `f ^ k` of the element
corresponding to an adic element is its residue modulo `(f) ^ k`, reduced modulo `g`. -/
theorem proj_adicCompletionEquiv_symm (hf : ∃ g ∈ cycloIndex R S, f ∣ g)
    (hSf : ∀ g ∈ cycloIndex R S, ∃ k, g ∣ f ^ k) {g : cycloIndex R S} {k : ℕ}
    (hgk : (g : R[X]) ∣ f ^ k) (z : AdicCompletion (Ideal.span {f}) R[X]) :
    proj g ((adicCompletionEquiv hf hSf).symm z) =
      AdjoinRoot.algHomOfDvd R (f ^ k) (g : R[X]) hgk
        ((f.powQuotEquiv k).symm (AdicCompletion.evalₐ _ k z)) := by
  rw [adicCompletionEquiv, AlgEquiv.symm_trans_apply, ← ContinuousAlgEquiv.symm_toAlgEquiv,
    ContinuousAlgEquiv.coe_toAlgEquiv, proj_cofinalEquiv_symm _ _ _ hgk,
    proj_powAdicCompletionEquiv_symm]

/-- The isomorphism with the adic completion extends the identity of `R[q]`. -/
@[simp]
theorem adicCompletionEquiv_fromPoly (hf : ∃ g ∈ cycloIndex R S, f ∣ g)
    (hSf : ∀ g ∈ cycloIndex R S, ∃ k, g ∣ f ^ k) (p : R[X]) :
    adicCompletionEquiv hf hSf (fromPoly R S p) = AdicCompletion.of _ _ p := by
  rw [adicCompletionEquiv_apply, toAdicCompletion_fromPoly]

/-- The inverse of the isomorphism with the adic completion sends the image of a polynomial to its
image in `R[q]^S`. -/
@[simp]
theorem adicCompletionEquiv_symm_of (hf : ∃ g ∈ cycloIndex R S, f ∣ g)
    (hSf : ∀ g ∈ cycloIndex R S, ∃ k, g ∣ f ^ k) (p : R[X]) :
    (adicCompletionEquiv hf hSf).symm (AdicCompletion.of _ _ p) = fromPoly R S p := by
  rw [AlgEquiv.symm_apply_eq, adicCompletionEquiv_fromPoly]

/-- The isomorphism with the adic completion is a homeomorphism for the adic topology of the
extended ideal. -/
theorem isHomeomorph_adicCompletionEquiv (hf : ∃ g ∈ cycloIndex R S, f ∣ g)
    (hSf : ∀ g ∈ cycloIndex R S, ∃ k, g ∣ f ^ k) :
    @IsHomeomorph _ _ _
      ((Ideal.span {f}).map (algebraMap R[X] (AdicCompletion (Ideal.span {f}) R[X]))).adicTopology
      (adicCompletionEquiv hf hSf) := by
  let _ : TopologicalSpace (AdicCompletion (Ideal.span {f}) R[X]) :=
    ((Ideal.span {f}).map (algebraMap R[X] (AdicCompletion (Ideal.span {f}) R[X]))).adicTopology
  rw [adicCompletionEquiv, AlgEquiv.coe_trans]
  exact (isHomeomorph_powAdicCompletionEquiv f).comp
    (cofinalEquiv (directed_dvd_pow f) _ hSf).toHomeomorph.isHomeomorph

variable (R) in
/-- **The divisor-set adic equivalence.** For a positive `m`, the completion of `R[q]` at the
divisors of `m` is the `(q ^ m - 1)`-adic completion of `R[q]`. -/
noncomputable def divisorsAdicEquiv {m : ℕ} (hm : 0 < m) :
    CycloCompletion R (m.divisors : Set ℕ) ≃ₐ[R]
      AdicCompletion (Ideal.span {(X ^ m - 1 : R[X])}) R[X] :=
  adicCompletionEquiv ⟨_, X_pow_sub_one_mem_cycloIndex hm subset_rfl, dvd_rfl⟩
    fun _ ↦ exists_dvd_X_pow_sub_one_pow fun _ hn _ ↦ Nat.dvd_of_mem_divisors hn

/-- The divisor-set adic equivalence is the map to the `(q ^ m - 1)`-adic completion. -/
theorem divisorsAdicEquiv_apply {m : ℕ} (hm : 0 < m) (x : CycloCompletion R (m.divisors : Set ℕ)) :
    divisorsAdicEquiv R hm x =
      toAdicCompletion ⟨_, X_pow_sub_one_mem_cycloIndex hm subset_rfl, dvd_rfl⟩ x := by
  rw [divisorsAdicEquiv, adicCompletionEquiv_apply]

/-- The reconstruction equation of the divisor-set adic equivalence: the residue modulo an index `g`
dividing `(q ^ m - 1) ^ k` of the element corresponding to an adic element is its residue modulo
`(q ^ m - 1) ^ k`, reduced modulo `g`. -/
theorem proj_divisorsAdicEquiv_symm {m : ℕ} (hm : 0 < m)
    {g : cycloIndex R (m.divisors : Set ℕ)} {k : ℕ} (hgk : (g : R[X]) ∣ (X ^ m - 1) ^ k)
    (z : AdicCompletion (Ideal.span {(X ^ m - 1 : R[X])}) R[X]) :
    proj g ((divisorsAdicEquiv R hm).symm z) =
      AdjoinRoot.algHomOfDvd R ((X ^ m - 1) ^ k) (g : R[X]) hgk
        (((X ^ m - 1 : R[X]).powQuotEquiv k).symm (AdicCompletion.evalₐ _ k z)) := by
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
    rw [AlgHom.id_toRingHom, Ideal.comap_id, Ideal.span_singleton_le_span_singleton]
    exact dvd_pow_sub_one_of_dvd h

variable {R} {l m n : ℕ}

/-- The transition is the map of completions induced by the identity of `R[q]`. -/
theorem orderAdicTransition_def (h : m ∣ n) :
    orderAdicTransition R h = AdicCompletion.mapₐ (AlgHom.id R R[X]) (by
      rw [AlgHom.id_toRingHom, Ideal.comap_id, Ideal.span_singleton_le_span_singleton]
      exact dvd_pow_sub_one_of_dvd h) := by
  rw [orderAdicTransition]

/-- The polynomial equation of the transition. -/
@[simp]
theorem orderAdicTransition_of (h : m ∣ n) (p : R[X]) :
    orderAdicTransition R h (AdicCompletion.of _ _ p) = AdicCompletion.of _ _ p :=
  AdicCompletion.mapₐ_of _ _ p

/-- The coordinate equation of the transition: modulo `(q ^ m - 1) ^ k`, the image of `z` is the
residue of `z` modulo `(q ^ n - 1) ^ k`, reduced modulo `(q ^ m - 1) ^ k`. -/
@[simp]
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
  rw [orderAdicTransition_def]
  exact AdicCompletion.continuous_mapₐ _ _

/-- For `m ∣ n`, the image of `x` in the `(q ^ n - 1)`-adic completion goes to its image in the
`(q ^ m - 1)`-adic completion. -/
theorem orderAdicTransition_toAdicCompletion {S : Set ℕ} (h : m ∣ n)
    (hn : ∃ g ∈ cycloIndex R S, (X ^ n - 1 : R[X]) ∣ g) (x : CycloCompletion R S) :
    orderAdicTransition R h (toAdicCompletion hn x) =
      toAdicCompletion (hn.imp fun _ hg ↦ ⟨hg.1, (dvd_pow_sub_one_of_dvd h).trans hg.2⟩) x := by
  rw [orderAdicTransition_def]
  exact mapₐ_id_toAdicCompletion hn (dvd_pow_sub_one_of_dvd h) x

/-- **Order restriction in the divisor-set presentation.** For `m ∣ n` with `0 < n`, the transition
from the `(q ^ n - 1)`-adic to the `(q ^ m - 1)`-adic completion is the restriction from the
divisors of `n` to those of `m`. -/
theorem orderAdicTransition_divisorsAdicEquiv (h : m ∣ n) (hn : 0 < n)
    (z : CycloCompletion R (n.divisors : Set ℕ)) :
    orderAdicTransition R h (divisorsAdicEquiv R hn z) =
      divisorsAdicEquiv R (Nat.pos_of_dvd_of_pos h hn)
        (restrict R (Finset.coe_subset.2 (Nat.divisors_subset_of_dvd hn.ne' h)) z) := by
  rw [divisorsAdicEquiv_apply, divisorsAdicEquiv_apply, toAdicCompletion_restrict,
    orderAdicTransition_toAdicCompletion]

end Transition

/-! ### Coefficient change on the adic completions -/

section CoefficientChange

variable {R R' R'' : Type*} [CommRing R] [CommRing R'] [CommRing R''] {f : R[X]} {f' : R'[X]}

/-- Coefficient change on adic completions of polynomial rings: for `φ : R →+* R'` and
`f' ∣ f.map φ`, the map from the `(f)`-adic completion of `R[q]` to the `(f')`-adic completion of
`R'[q]` induced by `Polynomial.map φ`. -/
noncomputable def adicCompletionMap (φ : R →+* R') (h : f' ∣ f.map φ) :
    AdicCompletion (Ideal.span {f}) R[X] →+* AdicCompletion (Ideal.span {f'}) R'[X] :=
  (AdicCompletion.mapₐ (mapRingHom φ).toIntAlgHom <| by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, Ideal.mem_span_singleton]
    simpa using h).toRingHom

/-- The polynomial equation of coefficient change. -/
@[simp]
theorem adicCompletionMap_of (φ : R →+* R') (h : f' ∣ f.map φ) (p : R[X]) :
    adicCompletionMap φ h (AdicCompletion.of _ _ p) = AdicCompletion.of _ _ (p.map φ) := by
  simp [adicCompletionMap]

/-- The coordinate equation of coefficient change: modulo `(f') ^ k`, it is the map
`R[q] ⧸ (f) ^ k → R'[q] ⧸ (f') ^ k` induced by `Polynomial.map φ`. -/
theorem evalₐ_adicCompletionMap (φ : R →+* R') (h : f' ∣ f.map φ) (k : ℕ)
    (z : AdicCompletion (Ideal.span {f}) R[X]) :
    AdicCompletion.evalₐ _ k (adicCompletionMap φ h z) =
      Ideal.quotientMap _ (mapRingHom φ) (by
        rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem,
          Ideal.mem_comap, Ideal.mem_span_singleton]
        simpa using pow_dvd_pow_of_dvd h k) (AdicCompletion.evalₐ _ k z) := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ k z)
  simp [adicCompletionMap, AdicCompletion.evalₐ_mapₐ, ← hp]

/-- Coefficient change is continuous for the adic topologies of the extended ideals. -/
theorem continuous_adicCompletionMap (φ : R →+* R') (h : f' ∣ f.map φ) :
    @Continuous _ _
      ((Ideal.span {f}).map
        (algebraMap R[X] (AdicCompletion (Ideal.span {f}) R[X]))).adicTopology
      ((Ideal.span {f'}).map
        (algebraMap R'[X] (AdicCompletion (Ideal.span {f'}) R'[X]))).adicTopology
      (adicCompletionMap φ h) :=
  AdicCompletion.continuous_mapₐ _ _

/-- Coefficient change along the identity is the identity. -/
@[simp]
theorem adicCompletionMap_id (h : f ∣ f.map (RingHom.id R)) :
    adicCompletionMap (RingHom.id R) h = RingHom.id _ :=
  RingHom.ext fun z ↦ AdicCompletion.ext_evalₐ fun k ↦ by
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ k z)
    simp [evalₐ_adicCompletionMap, ← hp]

/-- Coefficient changes compose. -/
@[simp]
theorem adicCompletionMap_adicCompletionMap (ψ : R' →+* R'') (φ : R →+* R') {f'' : R''[X]}
    (h₂ : f'' ∣ f'.map ψ) (h₁ : f' ∣ f.map φ) (z : AdicCompletion (Ideal.span {f}) R[X]) :
    adicCompletionMap ψ h₂ (adicCompletionMap φ h₁ z) =
      adicCompletionMap (ψ.comp φ)
        (h₂.trans (by simpa [Polynomial.map_map] using Polynomial.map_dvd ψ h₁)) z :=
  AdicCompletion.ext_evalₐ fun k ↦ by
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ k z)
    simp [evalₐ_adicCompletionMap, ← hp, Polynomial.map_map]

/-- For `f' ∣ f.map φ`, coefficient change maps the image of `x` in the `(f)`-adic completion of
`R[q]` to the image of its coefficient change in the `(f')`-adic completion of `R'[q]`. -/
theorem adicCompletionMap_toAdicCompletion (φ : R →+* R') (h : f' ∣ f.map φ) {S : Set ℕ}
    (hf : ∃ g ∈ cycloIndex R S, f ∣ g) (x : CycloCompletion R S) :
    adicCompletionMap φ h (toAdicCompletion hf x) =
      toAdicCompletion (hf.imp' (Polynomial.map φ) fun _ hg ↦
        ⟨map_mem_cycloIndex φ hg.1, h.trans (Polynomial.map_dvd φ hg.2)⟩) (map φ S x) :=
  AdicCompletion.ext_evalₐ fun k ↦ by
    obtain ⟨g, hg, hfg⟩ := hf
    -- Both residues modulo `(f') ^ k` are read off the residues modulo `g ^ k` and its image
    -- `(g ^ k).map φ`, an index of the completion over `R'`.
    have hgk : (g ^ k).map φ ∈ cycloIndex R' S := map_mem_cycloIndex φ (pow_mem hg k)
    have hfgk : f' ^ k ∣ (g ^ k).map φ := by
      simpa [Polynomial.map_pow] using pow_dvd_pow_of_dvd (h.trans (Polynomial.map_dvd φ hfg)) k
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (proj ⟨g ^ k, pow_mem hg k⟩ x)
    rw [evalₐ_adicCompletionMap, evalₐ_toAdicCompletion _ (g := ⟨g ^ k, pow_mem hg k⟩)
        (pow_dvd_pow_of_dvd hfg k), evalₐ_toAdicCompletion _ (g := ⟨_, hgk⟩) hfgk,
      proj_map φ (f := ⟨g ^ k, pow_mem hg k⟩) (f' := ⟨_, hgk⟩) dvd_rfl, ← hp]
    simp only [AdjoinRoot.map, AdjoinRoot.lift_mk, AdjoinRoot.algHomOfDvd_mk, powQuotEquiv_mk,
      Ideal.quotientMap_mk, coe_mapRingHom]
    rw [← Polynomial.eval₂_map, ← AdjoinRoot.algebraMap_eq, ← aeval_def, AdjoinRoot.aeval_eq,
      AdjoinRoot.algHomOfDvd_mk, powQuotEquiv_mk]

/-- Coefficient change commutes with the transitions between the order-adic completions. -/
theorem orderAdicTransition_adicCompletionMap (φ : R →+* R') {m n : ℕ} (h : m ∣ n)
    (z : AdicCompletion (Ideal.span {(X ^ n - 1 : R[X])}) R[X]) :
    orderAdicTransition R' h (adicCompletionMap φ (by simp) z) =
      adicCompletionMap φ (by simp) (orderAdicTransition R h z) :=
  AdicCompletion.ext_evalₐ fun k ↦ by
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ k z)
    simp [evalₐ_adicCompletionMap, ← hp]

/-- Coefficient change commutes with the divisor-set adic equivalences. -/
theorem adicCompletionMap_divisorsAdicEquiv (φ : R →+* R') {m : ℕ} (hm : 0 < m)
    (z : CycloCompletion R (m.divisors : Set ℕ)) :
    adicCompletionMap φ (by simp) (divisorsAdicEquiv R hm z) =
      divisorsAdicEquiv R' hm (map φ _ z) := by
  rw [divisorsAdicEquiv_apply, divisorsAdicEquiv_apply, adicCompletionMap_toAdicCompletion]

end CoefficientChange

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

/-- The transition equation as an equality of algebra maps. -/
@[simp]
theorem orderAdicTransition_comp_proj {m n : ℕ+} (h : (m : ℕ) ∣ n) :
    (orderAdicTransition R h).comp (proj n) = proj m :=
  AlgHom.ext (orderAdicTransition_proj h)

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
the limit. It is built like `TauCeti.PolyFamilyLimit.liftCompatAlgHom`, and its equations
`proj_lift`, `proj_comp_lift` and `lift_unique` follow
`TauCeti.PolyFamilyLimit.proj_liftCompatAlgHom`,
`TauCeti.PolyFamilyLimit.proj_comp_liftCompatAlgHom` and
`TauCeti.PolyFamilyLimit.liftCompatAlgHom_unique`. -/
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

/-- Composing the induced map with the coordinate at `m` recovers the algebra map `φ m`. -/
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

section Map

variable {R' R'' : Type*} [CommRing R'] [CommRing R'']

/-- Coefficient change `lim_m R[q]^∧_{(q ^ m - 1)} → lim_m R'[q]^∧_{(q ^ m - 1)}` along
`φ : R →+* R'`, coordinatewise. -/
noncomputable def map (φ : R →+* R') : OrderAdicLimit R →+* OrderAdicLimit R' :=
  (RingHom.pi fun m : ℕ+ ↦
      (adicCompletionMap φ (by simp)).comp (proj m (R := R)).toRingHom).codRestrict
    (orderAdicCompatSubalgebra R') fun y ↦ mem_orderAdicCompatSubalgebra.mpr fun m n h ↦ by
      simp [orderAdicTransition_adicCompletionMap]

/-- The coordinates of coefficient change are the coefficient changes of the coordinates. -/
@[simp]
theorem proj_map (φ : R →+* R') (m : ℕ+) (y : OrderAdicLimit R) :
    proj m (map φ y) = adicCompletionMap φ (by simp) (proj m y) := by
  simp [proj_apply, map]

/-- Coefficient change on the order-adic limit is continuous. -/
@[fun_prop, continuity]
theorem continuous_map (φ : R →+* R') : Continuous (map φ) :=
  continuous_iff.mpr fun m ↦ by
    let I : Ideal R[X] := Ideal.span {X ^ (m : ℕ) - 1}
    let I' : Ideal R'[X] := Ideal.span {X ^ (m : ℕ) - 1}
    let _ : TopologicalSpace (AdicCompletion I R[X]) :=
      (I.map (algebraMap R[X] (AdicCompletion I R[X]))).adicTopology
    let _ : TopologicalSpace (AdicCompletion I' R'[X]) :=
      (I'.map (algebraMap R'[X] (AdicCompletion I' R'[X]))).adicTopology
    convert (continuous_adicCompletionMap (f := X ^ (m : ℕ) - 1) (f' := X ^ (m : ℕ) - 1) φ
      (by simp)).comp (continuous_proj m) using 1
    exact funext (proj_map φ m)

/-- Coefficient change on the order-adic limit extends `Polynomial.map φ`. -/
@[simp]
theorem map_fromPoly (φ : R →+* R') (p : R[X]) :
    map φ (fromPoly R p) = fromPoly R' (p.map φ) :=
  ext fun m ↦ by simp

variable (R) in
/-- Coefficient change along the identity is the identity. -/
@[simp]
theorem map_id : map (RingHom.id R) = RingHom.id (OrderAdicLimit R) :=
  RingHom.ext fun _ ↦ ext fun _ ↦ by simp

theorem map_id_apply (y : OrderAdicLimit R) : map (RingHom.id R) y = y := by
  simp

/-- Coefficient changes compose. -/
@[simp]
theorem map_map (ψ : R' →+* R'') (φ : R →+* R') (y : OrderAdicLimit R) :
    map ψ (map φ y) = map (ψ.comp φ) y :=
  ext fun _ ↦ by simp

end Map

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
      ⟨_, X_pow_sub_one_mem_cycloIndex m.pos (Nat.coe_divisors_subset_setOf_pos _), dvd_rfl⟩)
    fun _ n h ↦ AlgHom.ext (orderAdicTransition_toAdicCompletion h
      ⟨_, X_pow_sub_one_mem_cycloIndex n.pos (Nat.coe_divisors_subset_setOf_pos _), dvd_rfl⟩)

private theorem proj_toOrderAdicLimit (m : ℕ+) (x : CycloCompletion R {n | 0 < n}) :
    OrderAdicLimit.proj m (toOrderAdicLimit x) =
      divisorsAdicEquiv R m.pos (restrict R (Nat.coe_divisors_subset_setOf_pos _) x) := by
  rw [divisorsAdicEquiv_apply, toAdicCompletion_restrict, toOrderAdicLimit,
    OrderAdicLimit.proj_lift]

/-- The product of a finite set `U` of positive orders, a positive order over whose divisors `U`
lies. -/
private noncomputable def finsetOrder (U : {U : Set ℕ // U ⊆ {n | 0 < n} ∧ U.Finite}) : ℕ+ :=
  ⟨∏ u ∈ U.property.right.toFinset, u,
    Finset.prod_pos fun _ hu ↦ U.property.left (U.property.right.mem_toFinset.1 hu)⟩

private theorem dvd_finsetOrder (U : {U : Set ℕ // U ⊆ {n | 0 < n} ∧ U.Finite}) {u : ℕ}
    (hu : u ∈ U.val) : u ∣ finsetOrder U :=
  Finset.dvd_prod_of_mem (fun u ↦ u) (U.property.right.mem_toFinset.2 hu)

private theorem subset_divisors_finsetOrder (U : {U : Set ℕ // U ⊆ {n | 0 < n} ∧ U.Finite}) :
    U.val ⊆ (((finsetOrder U : ℕ+) : ℕ).divisors : Set ℕ) := fun _ hu ↦
  Nat.mem_divisors.2 ⟨dvd_finsetOrder U hu, (finsetOrder U).ne_zero⟩

private theorem finsetOrder_dvd {U V : {U : Set ℕ // U ⊆ {n | 0 < n} ∧ U.Finite}}
    (h : U.val ⊆ V.val) : ((finsetOrder U : ℕ+) : ℕ) ∣ finsetOrder V :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Set.Finite.toFinset_subset_toFinset.2 h)

/-- The family over the finite sets of positive orders defined by an element `y` of the order-adic
limit: at `U`, the restriction to `U` of the element of the completion at the divisors of the
product of `U` that corresponds to the coordinate of `y` there. -/
private noncomputable def toFiniteSubsetLimit :
    OrderAdicLimit R →ₐ[R] FiniteSubsetLimit R {n | 0 < n} :=
  (AlgHom.pi fun U ↦ (restrict R (subset_divisors_finsetOrder U)).comp
      ((divisorsAdicEquiv R (finsetOrder U).pos).symm.toAlgHom.comp
        (OrderAdicLimit.proj (finsetOrder U)))).codRestrict _ fun y ↦
    mem_finiteSubsetCompatSubalgebra.2 fun U V h ↦ by
      -- Both sides are restrictions of the element at the divisors of the product of `V`, which
      -- the product of `U` divides.
      simp only [AlgHom.pi_apply, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, restrict_restrict]
      rw [← OrderAdicLimit.restrict_divisorsAdicEquiv_symm_proj (finsetOrder_dvd h) y,
        restrict_restrict]

private theorem proj_toFiniteSubsetLimit (U : {U : Set ℕ // U ⊆ {n | 0 < n} ∧ U.Finite})
    (y : OrderAdicLimit R) :
    FiniteSubsetLimit.proj U (toFiniteSubsetLimit y) =
      restrict R (subset_divisors_finsetOrder U)
        ((divisorsAdicEquiv R (finsetOrder U).pos).symm
          (OrderAdicLimit.proj (finsetOrder U) y)) := by
  simp [FiniteSubsetLimit.proj_apply, toFiniteSubsetLimit]

/-- At the divisors of a positive order `m`, the family of `y` is the element of the completion
corresponding to the coordinate of `y` at `m`. -/
private theorem proj_divisors_toFiniteSubsetLimit (m : ℕ+) (y : OrderAdicLimit R) :
    FiniteSubsetLimit.proj ⟨_, Nat.coe_divisors_subset_setOf_pos (m : ℕ), Finset.finite_toSet _⟩
        (toFiniteSubsetLimit y) =
      (divisorsAdicEquiv R m.pos).symm (OrderAdicLimit.proj m y) := by
  rw [proj_toFiniteSubsetLimit]
  exact OrderAdicLimit.restrict_divisorsAdicEquiv_symm_proj
    (dvd_finsetOrder _ (Nat.mem_divisors_self _ m.ne_zero)) y

/-- The element of the full completion corresponding to the family of `y` over the finite sets of
positive orders. -/
private noncomputable def ofOrderAdicLimit :
    OrderAdicLimit R →ₐ[R] CycloCompletion R {n | 0 < n} :=
  (finiteSubsetEquiv R {n | 0 < n}).symm.toAlgEquiv.toAlgHom.comp toFiniteSubsetLimit

private theorem proj_ofOrderAdicLimit (f : cycloIndex R {n | 0 < n}) {m : ℕ+}
    (hf : (f : R[X]) ∈ cycloIndex R ((m : ℕ).divisors : Set ℕ)) (y : OrderAdicLimit R) :
    proj f (ofOrderAdicLimit y) =
      PolyFamilyLimit.proj ⟨f, hf⟩
        ((divisorsAdicEquiv R m.pos).symm (OrderAdicLimit.proj m y)) := by
  rw [ofOrderAdicLimit, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    ContinuousAlgEquiv.coe_toAlgEquiv, proj_finiteSubsetEquiv_symm f (U := ⟨_,
      Nat.coe_divisors_subset_setOf_pos _, Finset.finite_toSet _⟩) hf,
    proj_divisors_toFiniteSubsetLimit]

private theorem restrict_ofOrderAdicLimit (m : ℕ+) (y : OrderAdicLimit R) :
    restrict R (Nat.coe_divisors_subset_setOf_pos _) (ofOrderAdicLimit y) =
      (divisorsAdicEquiv R m.pos).symm (OrderAdicLimit.proj m y) := by
  rw [ofOrderAdicLimit, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    ContinuousAlgEquiv.coe_toAlgEquiv]
  exact (restrict_finiteSubsetEquiv_symm
    ⟨_, Nat.coe_divisors_subset_setOf_pos _, Finset.finite_toSet _⟩ _).trans
    (proj_divisors_toFiniteSubsetLimit m y)

private theorem continuous_toOrderAdicLimit : Continuous (toOrderAdicLimit (R := R)) :=
  OrderAdicLimit.continuous_iff.mpr fun m ↦ by
    convert continuous_toAdicCompletion (R := R)
      ⟨_, X_pow_sub_one_mem_cycloIndex m.pos (Nat.coe_divisors_subset_setOf_pos _), dvd_rfl⟩ using 1
    exact funext fun x ↦ by
      rw [Function.comp_apply, proj_toOrderAdicLimit, divisorsAdicEquiv_apply,
        toAdicCompletion_restrict]

private theorem continuous_toFiniteSubsetLimit : Continuous (toFiniteSubsetLimit (R := R)) :=
  (FiniteSubsetLimit.continuous_iff R _).2 fun U ↦ by
    let I : Ideal R[X] := Ideal.span {X ^ ((finsetOrder U : ℕ+) : ℕ) - 1}
    let _ : TopologicalSpace (AdicCompletion I R[X]) :=
      (I.map (algebraMap R[X] (AdicCompletion I R[X]))).adicTopology
    have hsymm : Continuous (divisorsAdicEquiv R (finsetOrder U).pos).symm :=
      ((divisorsAdicEquiv R (finsetOrder U).pos).toEquiv.isHomeomorph_symm_iff.mpr
        (isHomeomorph_divisorsAdicEquiv _)).continuous
    convert (continuous_restrict (R := R) (subset_divisors_finsetOrder U)).comp
      (hsymm.comp (OrderAdicLimit.continuous_proj (finsetOrder U))) using 1
    exact funext (proj_toFiniteSubsetLimit U)

private theorem continuous_ofOrderAdicLimit : Continuous (ofOrderAdicLimit (R := R)) :=
  (finiteSubsetEquiv R {n | 0 < n}).symm.continuous.comp continuous_toFiniteSubsetLimit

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
      -- Read the residue modulo `f` off an order over whose divisors `f` is an index.
      obtain ⟨m, hm, hfm⟩ := exists_mem_cycloIndex_divisors hf
      lift m to ℕ+ using hm
      rw [AlgHom.comp_apply, proj_ofOrderAdicLimit ⟨f, hf⟩ hfm, proj_toOrderAdicLimit,
        AlgEquiv.symm_apply_apply, proj_mk_restrict, AlgHom.id_apply])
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
@[simp]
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
@[simp]
theorem restrict_orderAdicEquiv_symm (m : ℕ+) (y : OrderAdicLimit R) :
    restrict R (Nat.coe_divisors_subset_setOf_pos _) ((orderAdicEquiv R).symm y) =
      (divisorsAdicEquiv R m.pos).symm (OrderAdicLimit.proj m y) := by
  rw [orderAdicEquiv_symm_apply, restrict_ofOrderAdicLimit]

/-- **Naturality of the order-adic presentation.** The order-adic presentation commutes with
coefficient change. -/
theorem orderAdicEquiv_map {R' : Type*} [CommRing R'] (φ : R →+* R')
    (x : CycloCompletion R {n | 0 < n}) :
    orderAdicEquiv R' (map φ _ x) = OrderAdicLimit.map φ (orderAdicEquiv R x) :=
  OrderAdicLimit.ext fun m ↦ by
    rw [OrderAdicLimit.proj_map, proj_orderAdicEquiv, proj_orderAdicEquiv, restrict_map,
      adicCompletionMap_divisorsAdicEquiv]

/-- The order-adic limit is a topological ring: the order-adic presentation identifies its topology
and ring structure with those of the full completion. -/
instance OrderAdicLimit.instIsTopologicalRing : IsTopologicalRing (OrderAdicLimit R) := by
  have hi : Topology.IsInducing (orderAdicEquiv R).symm :=
    (orderAdicEquiv R).symm.toHomeomorph.isInducing
  have hc : Continuous (orderAdicEquiv R).symm := (orderAdicEquiv R).symm.continuous
  refine { continuous_add := ?_, continuous_mul := ?_, continuous_neg := ?_ } <;>
    refine hi.continuous_iff.2 ?_
  · convert (hc.comp continuous_fst).add (hc.comp continuous_snd) using 1
    exact funext fun p ↦ map_add (orderAdicEquiv R).symm p.fst p.snd
  · convert (hc.comp continuous_fst).mul (hc.comp continuous_snd) using 1
    exact funext fun p ↦ map_mul (orderAdicEquiv R).symm p.fst p.snd
  · convert hc.neg using 1
    exact funext fun y ↦ map_neg (orderAdicEquiv R).symm y

end Equiv

end CycloCompletion

end TauCeti
