/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced.Mackey
public import TauCeti.RepresentationTheory.Induction.Mackey.Topology
public import TauCeti.RepresentationTheory.Intertwining.DirectSum
public import TauCeti.RepresentationTheory.Smooth.CompactInduction

/-!
# The Mackey decomposition of a compactly induced representation

Let `H` and `Q` be subgroups of a topological group `G` and `σ` a representation of `H`. For
`s : G`, the conjugation `y ↦ s⁻¹ y s` maps the Mackey subgroup `Q ∩ s H s⁻¹` to `H`
(`TauCeti.mackeyToH`), and the pullback of `σ` along it is the *orbit representation*
`Representation.mackeyRep σ Q s`. For `x = s⁻¹` this is the representation `x⁻¹ · σ` of
`Q ∩ x⁻¹ H x`, on which `y` acts by `σ(x y x⁻¹)`. If `f` is a function on `G` with
`f (h g) = σ(h) f(g)`, then `q ↦ f (s⁻¹ q)` is a function on `Q` with the same property for the
orbit representation (`Representation.coindMackeyRes`). In the other direction, a covariant
function `φ` on `Q` extends by zero to a covariant function on `G`, supported on `H s⁻¹ Q`, whose
value at `h s⁻¹ q` is `σ(h) φ(q)` (`Representation.coindMackeyExtend`).

Now let `Q` be open. The orbits of `Q` on `G ⧸ H` are then open and closed, and the orbit of `s H`
is homeomorphic to `Q ⧸ (Q ∩ s H s⁻¹)` (`TauCeti.isOpenMap_mackeyCoset`,
`TauCeti.isClosedEmbedding_mackeyCoset`). So both maps preserve smoothness and compactness of
supports modulo the inducing subgroup, and a compact subset of `G ⧸ H` meets only finitely many
orbits. This gives the *Mackey decomposition*: the restriction to `Q` of `c-Ind_H^G σ` is the direct
sum, over the double cosets `Q s H`, of the compact inductions from `Q ∩ s H s⁻¹` to `Q` of the
orbit representations. The set of double cosets may be infinite, `H` is an arbitrary subgroup, and
`σ` need not be smooth.

## Main definitions

* `Representation.compactInductionMackeyRes`, `Representation.compactInductionMackeyExtend`:
  restriction to a double coset and extension by zero on compact induction, for `Q` open.
* `Representation.compactInductionMackeyEquiv`: the Mackey decomposition.

## Main results

* `Representation.compactInductionMackeyRes_compactInductionMackeyExtend`,
  `Representation.compactInductionMackeyRes_compactInductionMackeyExtend_of_ne`: restriction undoes
  extension by zero from the same double coset, and kills extension by zero from a different one.
* `Representation.compactInductionMackeyEquiv_apply_apply`: the component of `f` at the double coset
  of `s` is `q ↦ f (s⁻¹ q)`.
* `Representation.compactInductionMackeyEquiv_compactInductionMap`: the decomposition is natural in
  `σ`.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), 441–472, §5.1–5.2, pp. 459–460.
-/

public section

noncomputable section

open Function Set

open TauCeti

namespace Representation

section CompactInduction

variable {A G V W : Type*} [Semiring A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]
  [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module A W] {H Q : Subgroup G}
  (σ : Representation A H V)

/-- The orbit representations of a smooth representation are smooth. -/
instance isSmooth_mackeyRep [IsSmooth σ] (Q : Subgroup G) (s : G) : IsSmooth (σ.mackeyRep Q s) :=
  IsSmooth.comp (H.continuous_mackeyToH Q s)

/-- **Restriction to a double coset** on compact induction, for `Q` open: it sends `f` to
`q ↦ f (s⁻¹ q)`. -/
def compactInductionMackeyRes (hQ : IsOpen (Q : Set G)) (s : G) :
    IntertwiningMap (σ.compactInduction.toRepresentation.comp Q.subtype)
      (σ.mackeyRep Q s).compactInduction.toRepresentation :=
  ((σ.coindMackeyRes Q s).comp (σ.compactInduction.subtype.res Q.subtype)).codRestrict _ fun f ↦ by
    have hf := mem_compactInduction_iff.1 f.property
    rw [IntertwiningMap.comp_apply, IntertwiningMap.coe_res, Subrepresentation.coe_subtype]
    refine mem_compactInduction_iff.2 ⟨(σ.coindMackeyRes Q s).apply_mem_smoothVectors
      ((mem_smoothVectors_comp_subtype_iff _ hQ).2 hf.1), ?_⟩
    rw [coindSupport_coindMackeyRes]
    exact (isClosedEmbedding_mackeyCoset hQ s H).isCompact_preimage hf.2

/-- **Extension by zero from a double coset** on compact induction, for `Q` open. -/
def compactInductionMackeyExtend (hQ : IsOpen (Q : Set G)) (s : G) :
    (σ.mackeyRep Q s).compactInduction.toRepresentation.IntertwiningMap
      (σ.compactInduction.toRepresentation.comp Q.subtype) :=
  ((σ.coindMackeyExtend Q s).comp (σ.mackeyRep Q s).compactInduction.subtype).codRestrict
    (σ.compactInduction.res Q.subtype) fun φ ↦ by
      have hφ := mem_compactInduction_iff.1 φ.property
      rw [IntertwiningMap.comp_apply, Subrepresentation.coe_subtype]
      refine mem_compactInduction_iff.2 ⟨(mem_smoothVectors_comp_subtype_iff _ hQ).1 <|
        (σ.coindMackeyExtend Q s).apply_mem_smoothVectors hφ.1, ?_⟩
      rw [coindSupport_coindMackeyExtend]
      exact hφ.2.image (continuous_mackeyCoset s H Q)

variable {σ} (hQ : IsOpen (Q : Set G)) {s : G}

@[simp]
theorem coe_compactInductionMackeyRes (f : σ.compactInduction.toSubmodule) :
    (σ.compactInductionMackeyRes hQ s f).val = σ.coindMackeyRes Q s f.val := by
  rw [compactInductionMackeyRes, IntertwiningMap.codRestrict_apply_coe,
    IntertwiningMap.comp_apply, IntertwiningMap.coe_res, Subrepresentation.coe_subtype]

@[simp]
theorem coe_compactInductionMackeyExtend (φ : (σ.mackeyRep Q s).compactInduction.toSubmodule) :
    (σ.compactInductionMackeyExtend hQ s φ).val = σ.coindMackeyExtend Q s φ.val := by
  rw [compactInductionMackeyExtend]
  exact (IntertwiningMap.codRestrict_apply_coe _ (σ.compactInduction.res Q.subtype) _ φ).trans
    (by rw [IntertwiningMap.comp_apply, Subrepresentation.coe_subtype])

/-- On compact induction, restriction to a double coset undoes extension by zero from it. -/
@[simp]
theorem compactInductionMackeyRes_compactInductionMackeyExtend
    (φ : (σ.mackeyRep Q s).compactInduction.toSubmodule) :
    σ.compactInductionMackeyRes hQ s (σ.compactInductionMackeyExtend hQ s φ) = φ :=
  Subtype.ext <| by
    rw [coe_compactInductionMackeyRes, coe_compactInductionMackeyExtend,
      coindMackeyRes_coindMackeyExtend]

/-- On compact induction, restriction to one double coset kills extension by zero from a different
one. -/
theorem compactInductionMackeyRes_compactInductionMackeyExtend_of_ne {s' : G}
    (h : DoubleCoset.mk Q H s ≠ DoubleCoset.mk Q H s')
    (φ : (σ.mackeyRep Q s).compactInduction.toSubmodule) :
    σ.compactInductionMackeyRes hQ s' (σ.compactInductionMackeyExtend hQ s φ) = 0 :=
  Subtype.ext <| by
    rw [coe_compactInductionMackeyRes, coe_compactInductionMackeyExtend,
      coindMackeyRes_coindMackeyExtend_of_ne h, ZeroMemClass.coe_zero]

section Decomposition

open scoped DirectSum

variable (r : DoubleCoset.Quotient (Q : Set G) (H : Set G) → G)
  (hr : ∀ D, DoubleCoset.mk Q H (r D) = D)

include hr in
/-- A vector of compact induction is determined by its restrictions to the double cosets. -/
private theorem eq_of_compactInductionMackeyRes_eq {f f' : σ.compactInduction.toSubmodule}
    (h : ∀ D, σ.compactInductionMackeyRes hQ (r D) f = σ.compactInductionMackeyRes hQ (r D) f') :
    f = f' := by
  refine Subtype.ext (Subtype.ext (funext fun g ↦ ?_))
  obtain ⟨⟨D, u⟩, hu⟩ := (mackeyQuotientEquiv H Q r hr).surjective ((g⁻¹ : G) : G ⧸ H)
  induction u using QuotientGroup.induction_on with | H u =>
  rw [mackeyQuotientEquiv_apply, mackeyCoset_mk, QuotientGroup.eq] at hu
  -- `g = h s⁻¹ q` with `s = r D` and `q = u⁻¹`.
  have hg : g = H.subtype (⟨_, hu⟩ : H)⁻¹ * ((r D)⁻¹ * (u⁻¹ : Q)) := by
    simp [mul_assoc]
  have hD := congrFun (congrArg (fun v ↦ v.val.val) (h D)) u⁻¹
  simp only [coe_compactInductionMackeyRes, coindMackeyRes_apply] at hD
  rw [hg, mem_coindV.1 f.val.property, mem_coindV.1 f'.val.property, hD]

/-- A vector of compact induction restricts to zero on the double cosets that do not meet its
support. -/
private theorem compactInductionMackeyRes_eq_zero {f : σ.compactInduction.toSubmodule}
    (h : ¬(coindSupport f.val ∩ range (mackeyCoset s H Q)).Nonempty) :
    σ.compactInductionMackeyRes hQ s f = 0 := by
  refine Subtype.ext (Subtype.ext (funext fun q ↦ ?_))
  rw [coe_compactInductionMackeyRes]
  simp only [ZeroMemClass.coe_zero, Pi.zero_apply]
  by_contra hq
  refine h ⟨mackeyCoset s H Q ((q⁻¹ : Q) : Q ⧸ _), ?_, mem_range_self _⟩
  rw [← mem_preimage, ← coindSupport_coindMackeyRes]
  exact coindSupport_mk_inv_mem_iff.2 hq

open scoped Classical in
/-- The sum of the extensions by zero from the double cosets. -/
private def compactInductionMackeySum :
    (directSum fun D ↦ (σ.mackeyRep Q (r D)).compactInduction.toRepresentation).IntertwiningMap
      (σ.compactInduction.toRepresentation.comp Q.subtype) :=
  .directSumToModule fun D ↦ σ.compactInductionMackeyExtend hQ (r D)

include hr in
private theorem compactInductionMackeyRes_sum
    (x : ⨁ D, (σ.mackeyRep Q (r D)).compactInduction.toSubmodule)
    (D : DoubleCoset.Quotient (Q : Set G) (H : Set G)) :
    σ.compactInductionMackeyRes hQ (r D) (compactInductionMackeySum hQ r x) = x D := by
  classical
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, DirectSum.zero_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy, DirectSum.add_apply]
  | of D' φ =>
    rw [← DirectSum.lof_eq_of A, compactInductionMackeySum, IntertwiningMap.directSumToModule_lof]
    by_cases h : D' = D
    · subst h
      rw [DirectSum.lof_apply, compactInductionMackeyRes_compactInductionMackeyExtend]
    · rw [compactInductionMackeyRes_compactInductionMackeyExtend_of_ne hQ (by rwa [hr, hr]),
        DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]

include hr in
private theorem compactInductionMackeySum_bijective :
    Bijective (compactInductionMackeySum (σ := σ) hQ r) := by
  classical
  refine ⟨fun x y h ↦ DFinsupp.ext fun D ↦ ?_, fun f ↦ ?_⟩
  · rw [← compactInductionMackeyRes_sum hQ r hr x D, h, compactInductionMackeyRes_sum hQ r hr y D]
  · let T := (finite_setOf_inter_range_mackeyCoset_nonempty hQ H r hr
      (mem_compactInduction_iff.1 f.property).2).toFinset
    refine ⟨DirectSum.mk _ T fun D ↦ σ.compactInductionMackeyRes hQ (r D) f,
      eq_of_compactInductionMackeyRes_eq hQ r hr fun D ↦ ?_⟩
    rw [compactInductionMackeyRes_sum hQ r hr]
    by_cases hD : D ∈ T
    · exact DirectSum.mk_apply_of_mem hD
    · rw [DirectSum.mk_apply_of_notMem hD, compactInductionMackeyRes_eq_zero hQ
        fun h ↦ hD ((Set.Finite.mem_toFinset _).2 h)]

variable (σ) in
/-- **The Mackey decomposition of a compactly induced representation.** Let `Q` be an open subgroup
of `G`, and let `r D` be a representative of each double coset `D = Q s H`. The restriction to `Q`
of the compact induction of `σ` from `H` to `G` is the direct sum over `D` of the compact inductions
from `Q ∩ s H s⁻¹` to `Q`, `s = r D`, of the orbit representations `y ↦ σ(s⁻¹ y s)`. The component
of `f` at `D` is `q ↦ f (s⁻¹ q)` (`Representation.compactInductionMackeyEquiv_apply_apply`). -/
def compactInductionMackeyEquiv :
    Equiv (σ.compactInduction.toRepresentation.comp Q.subtype)
      (directSum fun D ↦ (σ.mackeyRep Q (r D)).compactInduction.toRepresentation) :=
  -- `IntertwiningMap.ofBijective` would need commutative coefficients.
  (Equiv.mk (.ofBijective (compactInductionMackeySum hQ r).toLinearMap
    (compactInductionMackeySum_bijective hQ r hr))
    (compactInductionMackeySum hQ r).isIntertwining').symm

/-- The inverse of the Mackey decomposition is the sum of the extensions by zero. This is the only
place where the definition of `compactInductionMackeyEquiv` is unfolded: it is the inverse of an
equivalence whose underlying function is that sum. -/
private theorem compactInductionMackeyEquiv_symm_apply
    (x : ⨁ D, (σ.mackeyRep Q (r D)).compactInduction.toSubmodule) :
    (σ.compactInductionMackeyEquiv hQ r hr).symm x = compactInductionMackeySum hQ r x :=
  rfl

/-- The component of the Mackey decomposition at a double coset is restriction to it. -/
theorem compactInductionMackeyEquiv_apply (f : σ.compactInduction.toSubmodule)
    (D : DoubleCoset.Quotient (Q : Set G) (H : Set G)) :
    σ.compactInductionMackeyEquiv hQ r hr f D = σ.compactInductionMackeyRes hQ (r D) f := by
  rw [← compactInductionMackeyRes_sum hQ r hr, ← compactInductionMackeyEquiv_symm_apply hQ r hr,
    Equiv.symm_apply_apply]

/-- The component of `f` at the double coset represented by `s` is `q ↦ f (s⁻¹ q)`. -/
@[simp]
theorem compactInductionMackeyEquiv_apply_apply (f : σ.compactInduction.toSubmodule)
    (D : DoubleCoset.Quotient (Q : Set G) (H : Set G)) (q : Q) :
    (σ.compactInductionMackeyEquiv hQ r hr f D).val.val q = f.val.val ((r D)⁻¹ * q) := by
  rw [compactInductionMackeyEquiv_apply, coe_compactInductionMackeyRes, coindMackeyRes_apply]

/-- The inverse of the Mackey decomposition is extension by zero on each summand. -/
@[simp]
theorem compactInductionMackeyEquiv_symm_lof
    [inst : DecidableEq (DoubleCoset.Quotient (Q : Set G) (H : Set G))]
    (D : DoubleCoset.Quotient (Q : Set G) (H : Set G))
    (φ : (σ.mackeyRep Q (r D)).compactInduction.toSubmodule) :
    (σ.compactInductionMackeyEquiv hQ r hr).symm (DirectSum.lof A _
      (fun D ↦ (σ.mackeyRep Q (r D)).compactInduction.toSubmodule) D φ) =
      σ.compactInductionMackeyExtend hQ (r D) φ := by
  classical
  obtain rfl : inst = fun _ _ ↦ Classical.propDecidable _ := Subsingleton.elim _ _
  rw [compactInductionMackeyEquiv_symm_apply, compactInductionMackeySum,
    IntertwiningMap.directSumToModule_lof]

/-- **Naturality of the Mackey decomposition**: an intertwining map `φ` of inducing representations
acts on each summand through the map of orbit representations given by `φ`. -/
theorem compactInductionMackeyEquiv_compactInductionMap {τ : Representation A H W}
    (φ : σ.IntertwiningMap τ) (f : σ.compactInduction.toSubmodule)
    (D : DoubleCoset.Quotient (Q : Set G) (H : Set G)) :
    τ.compactInductionMackeyEquiv hQ r hr (compactInductionMap φ f) D =
      compactInductionMap (φ.res (mackeyToH (r D) H Q))
        (σ.compactInductionMackeyEquiv hQ r hr f D) := by
  refine Subtype.ext (Subtype.ext (funext fun q ↦ ?_))
  rw [compactInductionMackeyEquiv_apply_apply, compactInductionMap_apply_apply,
    compactInductionMap_apply_apply, compactInductionMackeyEquiv_apply_apply,
    IntertwiningMap.coe_res]

end Decomposition

end CompactInduction

end Representation
