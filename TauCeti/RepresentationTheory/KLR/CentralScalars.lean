/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Polynomial.Components
public import TauCeti.RepresentationTheory.KLR.Polynomial.Factors
public import TauCeti.GroupTheory.Perm.Coxeter
public import TauCeti.GroupTheory.Perm.FiberSubgroup
public import TauCeti.RingTheory.MvPolynomial.PermInvariant.Basic
public import TauCeti.RingTheory.MvPolynomial.PermInvariant.Family
public import Mathlib.Algebra.Algebra.Pi

/-!
# Central polynomial scalars for coloured crossings

A polynomial family indexed by colour sequences is invariant when simultaneously permuting
its variables and its sequence labels leaves it fixed. Such families form a coefficient
subalgebra. Membership is detected by adjacent transpositions.

For finitely many strands, multiplication by a family intertwines all adjacent polynomial
crossings exactly when the family is invariant. Equal-colour crossings detect transposition
invariance through their Demazure branch; distinct-colour crossings detect it by cancellation
of their regular factors.
Thus this criterion works over arbitrary commutative rings, including rings with zero divisors.
It identifies the polynomial scalars in the commutant of the coloured polynomial action,
without assuming faithfulness of a presented algebra.

Families here are products over all sequences. For finitely many colours and strands these
products are finite, and hence are also the direct sums used in the polynomial representation. The
invariance and intertwining criteria are stated componentwise and need no finiteness of the
colour type.

An invariant family is determined on each orbit of colour sequences by its value at one
sequence `i` of that orbit, and this value can be any polynomial invariant under the permutations
preserving `i`, the Young subgroup `TauCeti.fiberSubgroup i`. Hence evaluation at `i`
(`TauCeti.KLR.evalFiberInvariants`) is onto these invariants, and the invariant families are the
product, over the orbits, of the invariants of the Young subgroups of chosen representatives
(`TauCeti.KLR.invariantPolynomialFamiliesEquivPi`). The orbit of the sequences of a fixed content
`ν` contributes the invariants of the symmetric group in the polynomial summands of the sequences
of content `ν`, and hence these are isomorphic to the polynomials invariant under the Young
subgroup of `ν`.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3
  (the polynomial representation).
-/

public section

noncomputable section

namespace TauCeti.KLR

open _root_.MvPolynomial BraidGroup

section Semiring

variable (I σ k : Type*) [CommSemiring k]

/-- Polynomial families invariant under simultaneous permutation of variables and colour
sequences. A permutation sends the source sequence `i` to `i ∘ w⁻¹`. -/
def invariantPolynomialFamilies : Subalgebra k ((σ → I) → MvPolynomial σ k) where
  carrier := {f | ∀ (w : Equiv.Perm σ) (i : σ → I),
    f (i ∘ ⇑w⁻¹) = rename w (f i)}
  algebraMap_mem' r := by simp
  add_mem' hf hg := by
    intro w i
    simp only [Pi.add_apply, map_add, hf w i, hg w i]
  mul_mem' hf hg := by
    intro w i
    simp only [Pi.mul_apply, map_mul, hf w i, hg w i]

variable {I σ k}

/-- The invariance equation characterizing the coefficient subalgebra. -/
@[simp]
theorem mem_invariantPolynomialFamilies {f : (σ → I) → MvPolynomial σ k} :
    f ∈ invariantPolynomialFamilies I σ k ↔
      ∀ (w : Equiv.Perm σ) (i : σ → I), f (i ∘ ⇑w⁻¹) = rename w (f i) := Iff.rfl

/-- A colour-dependent product in an extra indeterminate. Each bivariate factor is
evaluated with the indeterminate first and the strand variable second. -/
def colorPolynomialProduct [Fintype σ] (F : I → MvPolynomial (Fin 2) k)
    (i : σ → I) : Polynomial (MvPolynomial σ k) :=
  ∏ r, eval₂ (Polynomial.C.comp C) ![Polynomial.X, Polynomial.C (X r)] (F (i r))

/-- The defining strandwise product, before assembling sequence components. -/
theorem colorPolynomialProduct_def [Fintype σ] (F : I → MvPolynomial (Fin 2) k)
    (i : σ → I) :
    colorPolynomialProduct F i =
      ∏ r, eval₂ (Polynomial.C.comp C) ![Polynomial.X, Polynomial.C (X r)] (F (i r)) := (rfl)

/-- Permuting the sequence and the dot variables has the same effect on a colour product;
the extra polynomial indeterminate is fixed. -/
theorem colorPolynomialProduct_comp [Fintype σ] (F : I → MvPolynomial (Fin 2) k)
    (w : Equiv.Perm σ) (i : σ → I) :
    colorPolynomialProduct F (i ∘ ⇑w⁻¹) =
      (colorPolynomialProduct F i).map (rename (R := k) w).toRingHom := by
  have hr (p : MvPolynomial (Fin 2) k) (r : σ) :
      Polynomial.map (rename (R := k) w).toRingHom
          (eval₂ (Polynomial.C.comp C) ![Polynomial.X, Polynomial.C (X r)] p) =
        eval₂ (Polynomial.C.comp C) ![Polynomial.X, Polynomial.C (X (w r))] p := by
    rw [← Polynomial.coe_mapRingHom, MvPolynomial.eval₂_comp_left]
    congr 1
    · ext a
      simp
    · funext j
      fin_cases j <;> simp
  simp only [colorPolynomialProduct, Polynomial.map_prod, hr]
  exact Fintype.prod_equiv w.symm _ _ (fun r => by simp)

/-- Evaluate the extra indeterminate at the first variable and shift the strand variables
to the tail. Each colour factor uses the first variable and its corresponding tail variable. -/
theorem colorPolynomialProduct_eval₂ {n : ℕ} (F : I → MvPolynomial (Fin 2) k) (i : Fin n → I) :
    (colorPolynomialProduct F i).eval₂ (rename Fin.succ).toRingHom (X 0) =
      ∏ r : Fin n, rename ![0, r.succ] (F (i r)) := by
  rw [colorPolynomialProduct_def, ← Polynomial.coe_eval₂RingHom, map_prod]
  apply Finset.prod_congr rfl
  intro r _
  have h : (Polynomial.eval₂AlgHom (rename (R := k) Fin.succ)
        (X 0 : MvPolynomial (Fin (n + 1)) k) (fun _ => Commute.all _ _)).comp
        (aeval ![Polynomial.X, Polynomial.C (X r)]) =
      rename ![0, r.succ] := by
    ext s
    fin_cases s <;> simp
  have hcoeff : algebraMap k (Polynomial (MvPolynomial (Fin n) k)) =
      Polynomial.C.comp C := by
    ext a
    simp only [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, RingHom.comp_apply]
  simpa only [AlgHom.comp_apply, Polynomial.eval₂AlgHom_apply, MvPolynomial.aeval_def,
    hcoeff, Polynomial.coe_eval₂RingHom, AlgHom.toRingHom_eq_coe] using
    AlgHom.congr_fun h (F (i r))

/-- Every coefficient of a colour product is an invariant polynomial family. -/
theorem coeff_colorPolynomialProduct_mem_invariantPolynomialFamilies [Fintype σ]
    (F : I → MvPolynomial (Fin 2) k) (m : ℕ) :
    (fun i : σ → I => (colorPolynomialProduct F i).coeff m) ∈
      invariantPolynomialFamilies I σ k := by
  rw [mem_invariantPolynomialFamilies]
  intro w i
  simpa only [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using
    congrArg (fun p => p.coeff m) (colorPolynomialProduct_comp F w i)

/-- Symmetric polynomials give invariant constant families. -/
def constantSymmetricFamily : symmetricSubalgebra σ k →ₐ[k]
    invariantPolynomialFamilies I σ k :=
  (AlgHom.pi fun _ : σ → I ↦ (symmetricSubalgebra σ k).val).codRestrict
    (invariantPolynomialFamilies I σ k) fun p ↦ by
      intro w _
      exact (p.property w).symm

/-- The value of the invariant family associated to a symmetric polynomial. -/
@[simp]
theorem constantSymmetricFamily_apply (p : symmetricSubalgebra σ k) (i : σ → I) :
    (constantSymmetricFamily (I := I) p : (σ → I) → MvPolynomial σ k) i = p := (rfl)

/-- Invariant families form an algebra over the symmetric polynomials, through the constant
families. -/
instance : Algebra (symmetricSubalgebra σ k) (invariantPolynomialFamilies I σ k) :=
  (constantSymmetricFamily (I := I)).toRingHom.toAlgebra

/-- A symmetric polynomial acts on invariant families as its constant family. -/
@[simp]
theorem algebraMap_symmetricSubalgebra_invariantPolynomialFamilies
    (p : symmetricSubalgebra σ k) :
    algebraMap (symmetricSubalgebra σ k) (invariantPolynomialFamilies I σ k) p =
      constantSymmetricFamily p := (rfl)

/-- It suffices to check adjacent swaps to establish simultaneous invariance. -/
theorem mem_invariantPolynomialFamilies_iff_adjacent {n : ℕ}
    {f : (Fin n → I) → MvPolynomial (Fin n) k} :
    f ∈ invariantPolynomialFamilies I (Fin n) k ↔
      ∀ (r : Fin (n - 1)) (i : Fin n → I),
        f (i ∘ transposition r) = rename (transposition r) (f i) := by
  let : MulAction (Equiv.Perm (Fin n)) (Fin n → I) := {
    smul := fun w i => i ∘ ⇑w⁻¹
    one_smul := fun _ => rfl
    mul_smul := fun _ _ _ => rfl }
  have h := TauCeti.MvPolynomial.family_equivariant_iff_adjacent (f := f)
  -- Unpack the locally defined action before simplifying inverse transpositions.
  change (∀ (w : Equiv.Perm (Fin n)) i, f (i ∘ ⇑w⁻¹) = rename w (f i)) ↔
    (∀ r i, f (i ∘ ⇑(transposition r)⁻¹) = rename (transposition r) (f i)) at h
  simpa only [mem_invariantPolynomialFamilies, transposition_eq_swap, Equiv.swap_inv] using h

section Orbit

open TauCeti.MvPolynomial

variable {I σ k : Type*} [CommSemiring k]

/-- Along the orbit of `i`, an invariant family is determined by its value at `i`. -/
theorem apply_comp_eq_rename_of_mem {f : (σ → I) → MvPolynomial σ k}
    (hf : f ∈ invariantPolynomialFamilies I σ k) (i : σ → I) (w : Equiv.Perm σ) :
    f (i ∘ ⇑w) = rename ⇑w⁻¹ (f i) := by
  simpa only [inv_inv] using hf w⁻¹ i

/-- The value of an invariant family at `i` is invariant under the permutations preserving `i`. -/
theorem apply_mem_permInvariants_of_mem {f : (σ → I) → MvPolynomial σ k}
    (hf : f ∈ invariantPolynomialFamilies I σ k) (i : σ → I) :
    f i ∈ permInvariants k (fiberSubgroup i) := by
  rw [mem_permInvariants]
  intro w hw
  rw [← hf w i, comp_eq_self_iff_mem_fiberSubgroup.mpr (inv_mem hw)]

variable (I k) in
/-- Evaluation of invariant families at a colour sequence `i`, with values in the polynomials
invariant under the permutations preserving `i`. -/
def evalFiberInvariants (i : σ → I) :
    invariantPolynomialFamilies I σ k →ₐ[k] permInvariants k (fiberSubgroup i) :=
  ((Pi.evalAlgHom k (fun _ ↦ MvPolynomial σ k) i).comp
    (invariantPolynomialFamilies I σ k).val).codRestrict _ fun f ↦
      apply_mem_permInvariants_of_mem f.property i

@[simp]
theorem coe_evalFiberInvariants_apply (i : σ → I) (f : invariantPolynomialFamilies I σ k) :
    (evalFiberInvariants I k i f : MvPolynomial σ k) = (f : (σ → I) → MvPolynomial σ k) i :=
  (rfl)

/-- Two invariant families have the same value at `i` exactly when they agree on the orbit
of `i`. -/
theorem evalFiberInvariants_eq_iff {i : σ → I} {f g : invariantPolynomialFamilies I σ k} :
    evalFiberInvariants I k i f = evalFiberInvariants I k i g ↔
      ∀ w : Equiv.Perm σ, (f : (σ → I) → MvPolynomial σ k) (i ∘ ⇑w) =
        (g : (σ → I) → MvPolynomial σ k) (i ∘ ⇑w) := by
  refine ⟨fun h w ↦ ?_, fun h ↦ Subtype.ext (by simpa using h 1)⟩
  have hi := congrArg Subtype.val h
  rw [coe_evalFiberInvariants_apply, coe_evalFiberInvariants_apply] at hi
  rw [apply_comp_eq_rename_of_mem f.property, apply_comp_eq_rename_of_mem g.property, hi]

open Classical in
/-- The family supported on the orbit of `i` whose value at `i ∘ w` is `rename w⁻¹ p`. -/
private noncomputable def orbitFamily (i : σ → I) (p : MvPolynomial σ k) :
    (σ → I) → MvPolynomial σ k :=
  fun j ↦ if h : ∃ w : Equiv.Perm σ, i ∘ ⇑w = j then rename ⇑h.choose⁻¹ p else 0

private theorem orbitFamily_comp {i : σ → I} {p : MvPolynomial σ k}
    (hp : p ∈ permInvariants k (fiberSubgroup i)) (w : Equiv.Perm σ) :
    orbitFamily i p (i ∘ ⇑w) = rename ⇑w⁻¹ p := by
  have h : ∃ v : Equiv.Perm σ, i ∘ ⇑v = i ∘ ⇑w := ⟨w, rfl⟩
  simp only [orbitFamily, h, dite_true]
  refine rename_eq_rename_of_inv_mul_mem hp ?_
  rw [inv_inv, mem_fiberSubgroup]
  intro a
  simpa using (congrFun h.choose_spec (h.choose⁻¹ a)).symm

private theorem orbitFamily_of_not_exists {i j : σ → I} (p : MvPolynomial σ k)
    (h : ¬∃ w : Equiv.Perm σ, i ∘ ⇑w = j) : orbitFamily i p j = 0 := by
  simp only [orbitFamily, h, dite_false]

private theorem orbitFamily_mem {i : σ → I} {p : MvPolynomial σ k}
    (hp : p ∈ permInvariants k (fiberSubgroup i)) :
    orbitFamily i p ∈ invariantPolynomialFamilies I σ k := by
  intro u j
  by_cases h : ∃ w : Equiv.Perm σ, i ∘ ⇑w = j
  · obtain ⟨w, rfl⟩ := h
    simp only [Function.comp_assoc, ← Equiv.Perm.coe_mul, orbitFamily_comp hp, rename_rename,
      mul_inv_rev, inv_inv]
  · have h' : ¬∃ w : Equiv.Perm σ, i ∘ ⇑w = j ∘ ⇑u⁻¹ := by
      rintro ⟨w, hw⟩
      refine h ⟨w * u, funext fun a ↦ ?_⟩
      simpa using congrFun hw (u a)
    rw [orbitFamily_of_not_exists p h, orbitFamily_of_not_exists p h', map_zero]

/-- Every polynomial invariant under the permutations preserving `i` is the value at `i` of an
invariant family. -/
theorem evalFiberInvariants_surjective (i : σ → I) :
    Function.Surjective (evalFiberInvariants I k i) := fun p ↦
  ⟨⟨orbitFamily i p, orbitFamily_mem p.property⟩, Subtype.ext <| by
    simpa using orbitFamily_comp p.property 1⟩

open MulAction in
/-- The invariant family whose value at the representative of each orbit is prescribed. -/
private noncomputable def ofOrbitValues
    (g : ∀ O : orbitRel.Quotient (Equiv.Perm σ)ᵈᵐᵃ (σ → I),
      permInvariants k (fiberSubgroup O.out)) :
    invariantPolynomialFamilies I σ k :=
  ⟨fun j ↦ orbitFamily (⟦j⟧ : orbitRel.Quotient (Equiv.Perm σ)ᵈᵐᵃ (σ → I)).out (g ⟦j⟧) j,
    fun u j ↦ by
      have h : (⟦j ∘ ⇑u⁻¹⟧ : orbitRel.Quotient (Equiv.Perm σ)ᵈᵐᵃ (σ → I)) = ⟦j⟧ :=
        -- The domain action of `DomMulAct.mk u⁻¹` is precomposition by `u⁻¹`.
        orbitRel.Quotient.quotient_smul_eq (g := DomMulAct.mk u⁻¹)
      beta_reduce
      rw [h]
      exact orbitFamily_mem (g ⟦j⟧).property u j⟩

open MulAction in
private theorem ofOrbitValues_out_comp
    (g : ∀ O : orbitRel.Quotient (Equiv.Perm σ)ᵈᵐᵃ (σ → I),
      permInvariants k (fiberSubgroup O.out))
    (O : orbitRel.Quotient (Equiv.Perm σ)ᵈᵐᵃ (σ → I)) (w : Equiv.Perm σ) :
    (ofOrbitValues g : (σ → I) → MvPolynomial σ k) (O.out ∘ ⇑w) = rename ⇑w⁻¹ (g O).val := by
  have h : (⟦O.out ∘ ⇑w⟧ : orbitRel.Quotient (Equiv.Perm σ)ᵈᵐᵃ (σ → I)) = O :=
    -- The domain action of `DomMulAct.mk w` is precomposition by `w`.
    (orbitRel.Quotient.quotient_smul_eq (g := DomMulAct.mk w)).trans (Quotient.out_eq O)
  -- `ofOrbitValues g` evaluates by definition to `orbitFamily` at the orbit of its argument.
  change orbitFamily (⟦O.out ∘ ⇑w⟧ : orbitRel.Quotient (Equiv.Perm σ)ᵈᵐᵃ (σ → I)).out
    (g ⟦O.out ∘ ⇑w⟧).val (O.out ∘ ⇑w) = _
  rw [h]
  exact orbitFamily_comp (g O).property w

open MulAction in
variable (I σ k) in
/-- Invariant families decompose as the product, over the orbits of colour sequences under
permutation of the positions, of the polynomials invariant under the permutations preserving a
chosen representative of each orbit. The component at an orbit is the value at its
representative. -/
noncomputable def invariantPolynomialFamiliesEquivPi : invariantPolynomialFamilies I σ k ≃ₐ[k]
    ∀ O : orbitRel.Quotient (Equiv.Perm σ)ᵈᵐᵃ (σ → I), permInvariants k (fiberSubgroup O.out) where
  toFun f O := evalFiberInvariants I k O.out f
  invFun := ofOrbitValues
  left_inv f := by
    refine Subtype.ext (funext fun j ↦ ?_)
    obtain ⟨w, hw⟩ := mem_orbit_domMulAct_iff.mp
      (orbitRel_apply.mp (Quotient.mk_out (s := orbitRel _ _) j))
    have hw' : (⟦j⟧ : orbitRel.Quotient (Equiv.Perm σ)ᵈᵐᵃ (σ → I)).out ∘ ⇑w⁻¹ = j := by
      rw [← hw]
      ext a
      simp
    have key := ofOrbitValues_out_comp (fun O ↦ evalFiberInvariants I k O.out f) ⟦j⟧ w⁻¹
    rw [coe_evalFiberInvariants_apply, ← apply_comp_eq_rename_of_mem f.property, hw'] at key
    exact key
  right_inv g := funext fun O ↦ Subtype.ext <| by
    simpa using ofOrbitValues_out_comp g O 1
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ map_smul _ _ _

open MulAction in
/-- The component of an invariant family at an orbit is its value at the orbit's
representative. -/
@[simp]
theorem invariantPolynomialFamiliesEquivPi_apply (f : invariantPolynomialFamilies I σ k)
    (O : orbitRel.Quotient (Equiv.Perm σ)ᵈᵐᵃ (σ → I)) :
    invariantPolynomialFamiliesEquivPi I σ k f O = evalFiberInvariants I k O.out f :=
  (rfl)

open MulAction in
/-- The invariant family with prescribed components takes the value `rename w⁻¹ (g O)` at the
sequence obtained from the representative of `O` by the permutation `w`. Every colour sequence
has this form. -/
@[simp]
theorem invariantPolynomialFamiliesEquivPi_symm_apply_out_comp
    (g : ∀ O : orbitRel.Quotient (Equiv.Perm σ)ᵈᵐᵃ (σ → I),
      permInvariants k (fiberSubgroup O.out))
    (O : orbitRel.Quotient (Equiv.Perm σ)ᵈᵐᵃ (σ → I)) (w : Equiv.Perm σ) :
    ((invariantPolynomialFamiliesEquivPi I σ k).symm g : (σ → I) → MvPolynomial σ k)
      (O.out ∘ ⇑w) =
      rename ⇑w⁻¹ (g O).val :=
  ofOrbitValues_out_comp g O w

open MulAction in
/-- The invariant family with prescribed components takes the value `g O` at the representative
of `O`. -/
@[simp]
theorem invariantPolynomialFamiliesEquivPi_symm_apply_out
    (g : ∀ O : orbitRel.Quotient (Equiv.Perm σ)ᵈᵐᵃ (σ → I),
      permInvariants k (fiberSubgroup O.out))
    (O : orbitRel.Quotient (Equiv.Perm σ)ᵈᵐᵃ (σ → I)) :
    ((invariantPolynomialFamiliesEquivPi I σ k).symm g : (σ → I) → MvPolynomial σ k) O.out =
      (g O).val := by
  simpa using invariantPolynomialFamiliesEquivPi_symm_apply_out_comp g O 1

end Orbit

end Semiring

section Crossings

variable {I σ k : Type*} [CommRing k] [LinearOrder I] [DecidableEq σ]
  {A : SymmetrizableDatum I} (P : Parameters A k)

/-- Multiplication by a family intertwines one coloured crossing precisely when its two
components are related by the corresponding variable swap. -/
theorem Parameters.polynomialCrossing_mul_family_iff
    (f : (σ → I) → MvPolynomial σ k) (i : σ → I) {a b : σ} (hab : a ≠ b) :
    (∀ p, polynomialCrossing P.crossingFactor (i a) (i b) hab (f i * p) =
      f (i ∘ Equiv.swap a b) * polynomialCrossing P.crossingFactor (i a) (i b) hab p) ↔
    f (i ∘ Equiv.swap a b) = rename (Equiv.swap a b) (f i) := by
  by_cases hi : i a = i b
  · have hs : i ∘ Equiv.swap a b = i := funext (Equiv.apply_swap_eq_self hi)
    simp only [hs, hi, polynomialCrossing_self, LinearMap.neg_apply]
    constructor
    · intro h
      have h1 := h 1
      have hd : demazure k hab (f i) = 0 := by simpa using h1
      exact ((demazure_eq_zero_iff hab).mp hd).symm
    · intro hf p
      rw [demazure_mul_of_rename_eq hab hf.symm, mul_neg]
  · simp only [polynomialCrossing_apply_of_ne _ hi, map_mul]
    constructor
    · intro h
      have h1 := h 1
      simp only [map_one, mul_one] at h1
      exact ((P.isRegular_rename_crossingFactor hi hab.symm).left
        (h1.trans (mul_comm _ _))).symm
    · intro hf p
      rw [hf]
      ring

/-- A diagonal multiplication commutes with a crossing component exactly when its source
and target coefficients are related by the corresponding variable transposition.
The labelling embeds the indices into colour sequences and identifies the target swap. -/
theorem Parameters.commute_mulLeft_polynomialCrossingComponent_iff
    {J : Type*} [DecidableEq J] (ι : J → σ → I) (hι : Function.Injective ι)
    (f : J → MvPolynomial σ k) {a b : σ} (hab : a ≠ b) (i j : J)
    (hj : ι j = ι i ∘ Equiv.swap a b) :
    Commute (LinearMap.mulLeft k f)
        (polynomialCrossingComponent P.crossingFactor hab i j (ι i a) (ι i b)) ↔
      f j = rename (Equiv.swap a b) (f i) := by
  let g := Function.extend ι f 0
  have hg (i : J) : g (ι i) = f i := hι.extend_apply f 0 i
  have hlocal := P.polynomialCrossing_mul_family_iff g (ι i) hab
  rw [← hj, hg, hg] at hlocal
  rw [← hlocal]
  constructor
  · intro h p
    have he := congrArg (fun T : Module.End k (J → MvPolynomial σ k) =>
      T (Pi.single i p) j) h.eq
    simpa [mul_apply_eq_comp, ← Pi.single_mul_right, ← Pi.single_mul_left] using he.symm
  · intro h
    rw [commute_iff_eq]
    apply LinearMap.ext
    intro q
    simpa only [mul_apply_eq_comp, polynomialCrossingComponent_apply,
      LinearMap.mulLeft_apply, ← Pi.single_mul_right, Pi.mul_apply] using
      congrArg (Pi.single j) (h (q i)).symm

/-- Invariant polynomial families are exactly the scalar multiplications intertwining all
adjacent coloured crossings. This is a componentwise commutant criterion: both the source and
target sequence of each crossing occur in the equation. -/
theorem Parameters.mem_invariantPolynomialFamilies_iff_crossings {n : ℕ}
    {f : (Fin n → I) → MvPolynomial (Fin n) k} :
    f ∈ invariantPolynomialFamilies I (Fin n) k ↔
      ∀ (r : Fin (n - 1)) (i : Fin n → I) (p : MvPolynomial (Fin n) k),
        polynomialCrossing P.crossingFactor (i (strand r)) (i (strandSucc r))
            (strand_ne_strandSucc r) (f i * p) =
          f (i ∘ transposition r) *
            polynomialCrossing P.crossingFactor (i (strand r)) (i (strandSucc r))
              (strand_ne_strandSucc r) p := by
  rw [mem_invariantPolynomialFamilies_iff_adjacent]
  exact forall_congr' fun r ↦ forall_congr' fun i ↦ by
    simpa only [transposition_eq_swap] using
      (P.polynomialCrossing_mul_family_iff f i (strand_ne_strandSucc r)).symm

end Crossings

end TauCeti.KLR
