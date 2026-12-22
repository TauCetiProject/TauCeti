/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
is homeomorphic to `Q ⧸ (Q ∩ s H s⁻¹)`
(`TauCeti.isClosedEmbedding_mackeyCoset`). So both maps preserve smoothness and compactness of
supports modulo the inducing subgroup, and a compact subset of `G ⧸ H` meets only finitely many
orbits. This gives the *Mackey decomposition*: the restriction to `Q` of `c-Ind_H^G σ` is the direct
sum, over the double cosets `Q s H`, of the compact inductions from `Q ∩ s H s⁻¹` to `Q` of the
orbit representations. The set of double cosets may be infinite, `H` is an arbitrary subgroup, and
`σ` need not be smooth.

## Main definitions

* `Representation.mackeyRep σ Q s`: the orbit representation.
* `Representation.coindMackeyRes`, `Representation.coindMackeyExtend`: restriction of coinduced
  functions to a double coset, and extension by zero.
* `Representation.compactInductionMackeyRes`, `Representation.compactInductionMackeyExtend`: the
  same maps on compact induction, for `Q` open.
* `Representation.compactInductionMackeyEquiv`: the Mackey decomposition.

## Main results

* `TauCeti.isClosedEmbedding_mackeyCoset`: for `Q` open, the orbit map
  `Q ⧸ (Q ∩ s H s⁻¹) → G ⧸ H` is a closed embedding.
* `Representation.compactInductionMackeyEquiv_apply`: the component of `f` at the double coset of
  `s` is `q ↦ f (s⁻¹ q)`.
* `Representation.compactInductionMackeyEquiv_compactInductionMap`: the decomposition is natural in
  `σ`.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), 441–472, §5.1–5.2, pp. 459–460.
-/

public section

noncomputable section

open Function Set Topology
open scoped Pointwise

open TauCeti

namespace Representation

section Coind

variable {A G V W : Type*} [Semiring A] [Group G] [AddCommMonoid V] [Module A V]
  [AddCommMonoid W] [Module A W] {H : Subgroup G}

/-- **The orbit representation**: the representation of the Mackey subgroup `Q ∩ s H s⁻¹` on which
`y` acts by `σ(s⁻¹ y s)`. -/
abbrev mackeyRep (σ : Representation A H V) (Q : Subgroup G) (s : G) :
    Representation A ((mackeySubgroup s H Q).subgroupOf Q) V :=
  σ.comp (mackeyToH s H Q)

/-- An intertwining map is also one of the orbit representations. -/
def IntertwiningMap.mackeyRepMap {σ : Representation A H V} {τ : Representation A H W}
    (φ : σ.IntertwiningMap τ) (Q : Subgroup G) (s : G) :
    (σ.mackeyRep Q s).IntertwiningMap (τ.mackeyRep Q s) where
  toLinearMap := φ.toLinearMap
  isIntertwining' y := φ.isIntertwining' (mackeyToH s H Q y)

@[simp]
theorem IntertwiningMap.mackeyRepMap_apply {σ : Representation A H V} {τ : Representation A H W}
    (φ : σ.IntertwiningMap τ) (Q : Subgroup G) (s : G) (v : V) : φ.mackeyRepMap Q s v = φ v :=
  (rfl)

variable (σ : Representation A H V) (Q : Subgroup G) (s : G)

/-- **Restriction to a double coset**: the map sending a function `f` on `G` with
`f (h g) = σ(h) f(g)` to the function `q ↦ f (s⁻¹ q)` on `Q`. -/
def coindMackeyRes : IntertwiningMap ((σ.coind H.subtype).comp Q.subtype)
    ((σ.mackeyRep Q s).coind ((mackeySubgroup s H Q).subgroupOf Q).subtype) where
  toFun f := ⟨fun q ↦ f.val (s⁻¹ * q), mem_coindV.2 fun y q ↦ by
    rw [MonoidHom.comp_apply, ← f.property]
    simp [mul_assoc]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  isIntertwining' q := LinearMap.ext fun f ↦ Subtype.ext <| funext fun q' ↦
    congrArg f.val (by simp [mul_assoc])

variable {σ Q s}

@[simp]
theorem coindMackeyRes_apply (f : σ.coindV H.subtype) (q : Q) :
    (σ.coindMackeyRes Q s f).val q = f.val (s⁻¹ * q) :=
  (rfl)

/-- The support of the restriction of `f` to a double coset is the part of the support of `f` in the
corresponding orbit. -/
theorem coindSupport_coindMackeyRes (f : σ.coindV H.subtype) :
    coindSupport (σ.coindMackeyRes Q s f) = mackeyCoset s H Q ⁻¹' coindSupport f := by
  ext u
  induction u using QuotientGroup.induction_on with | H u =>
  obtain ⟨q, rfl⟩ := inv_surjective u
  have h : mackeyCoset s H Q ((q⁻¹ : Q) : Q ⧸ _) = (((s⁻¹ * q)⁻¹ : G) : G ⧸ H) := by simp
  rw [mem_preimage, h, coindSupport_mk_inv_mem_iff, coindSupport_mk_inv_mem_iff,
    coindMackeyRes_apply]

/-- Two expressions `h s⁻¹ q = h' s⁻¹ q'` give the same value `σ(h) φ(q) = σ(h') φ(q')`, for `φ`
covariant under the orbit representation. -/
private theorem apply_eq_of_mul_inv_mul_eq
    (φ : (σ.mackeyRep Q s).coindV ((mackeySubgroup s H Q).subgroupOf Q).subtype) {h h' : H}
    {q q' : Q} (e : (h : G) * s⁻¹ * q = h' * s⁻¹ * q') : σ h (φ.val q) = σ h' (φ.val q') := by
  -- `y = q q'⁻¹` lies in the Mackey subgroup, and `s⁻¹ y s = h⁻¹ h'`.
  have hy : s⁻¹ * ((q * q'⁻¹ : Q) : G) * s = (h⁻¹ * h' : H) := by
    have : (q : G) = s * (h : G)⁻¹ * (h' * s⁻¹ * q') := by rw [← e]; group
    push_cast
    rw [this]
    group
  let y : (mackeySubgroup s H Q).subgroupOf Q := ⟨q * q'⁻¹, Subgroup.mem_subgroupOf.2
    (mem_mackeySubgroup_iff.2 ⟨SetLike.coe_mem _, hy ▸ SetLike.coe_mem _⟩)⟩
  have hq : q = (y : Q) * q' := (inv_mul_cancel_right q q').symm
  have hyh : mackeyToH s H Q y = h⁻¹ * h' := Subtype.ext ((coe_mackeyToH_apply s H Q y).trans hy)
  have hφ : φ.val q = σ (h⁻¹ * h') (φ.val q') := by
    rw [← hyh]
    exact (congrArg φ.val hq).trans (φ.property y q')
  rw [hφ, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]

open scoped Classical in
/-- The extension by zero of a covariant function on `Q` to `G`, as a function. -/
private def mackeyExtendFun
    (φ : (σ.mackeyRep Q s).coindV ((mackeySubgroup s H Q).subgroupOf Q).subtype) (g : G) : V :=
  if e : ∃ p : H × Q, (p.1 : G) * s⁻¹ * p.2 = g then σ e.choose.1 (φ.val e.choose.2) else 0

private theorem mackeyExtendFun_mul
    (φ : (σ.mackeyRep Q s).coindV ((mackeySubgroup s H Q).subgroupOf Q).subtype) (h : H) (q : Q) :
    mackeyExtendFun φ (h * s⁻¹ * q) = σ h (φ.val q) := by
  have e : ∃ p : H × Q, (p.1 : G) * s⁻¹ * p.2 = h * s⁻¹ * q := ⟨(h, q), rfl⟩
  rw [mackeyExtendFun, dite_eq_left e]
  exact apply_eq_of_mul_inv_mul_eq φ e.choose_spec

private theorem mackeyExtendFun_eq_zero
    (φ : (σ.mackeyRep Q s).coindV ((mackeySubgroup s H Q).subgroupOf Q).subtype) {g : G}
    (hg : ¬∃ p : H × Q, (p.1 : G) * s⁻¹ * p.2 = g) : mackeyExtendFun φ g = 0 :=
  dite_eq_right hg

omit [AddCommMonoid V] in
/-- Two functions on `G` with values in `V` agree if they agree on `H s⁻¹ Q` and both vanish off
it. -/
private theorem funext_doubleCoset {f f' : G → V} (h : ∀ (h : H) (q : Q),
      f (h * s⁻¹ * q) = f' (h * s⁻¹ * q))
    (h₀ : ∀ g, (¬∃ p : H × Q, (p.1 : G) * s⁻¹ * p.2 = g) → f g = f' g) : f = f' :=
  funext fun g ↦ by
    by_cases e : ∃ p : H × Q, (p.1 : G) * s⁻¹ * p.2 = g
    · obtain ⟨p, rfl⟩ := e
      exact h p.1 p.2
    · exact h₀ g e

variable (σ Q s)

/-- **Extension by zero from a double coset**: the map sending a covariant function `φ` on `Q` to
the function on `G` that vanishes off `H s⁻¹ Q` and whose value at `h s⁻¹ q` is `σ(h) φ(q)`. -/
def coindMackeyExtend :
    ((σ.mackeyRep Q s).coind ((mackeySubgroup s H Q).subgroupOf Q).subtype).IntertwiningMap
      ((σ.coind H.subtype).comp Q.subtype) where
  toFun φ := ⟨mackeyExtendFun φ, mem_coindV.2 fun h g ↦ by
    rw [Subgroup.subtype_apply]
    by_cases e : ∃ p : H × Q, (p.1 : G) * s⁻¹ * p.2 = g
    · obtain ⟨p, rfl⟩ := e
      rw [mackeyExtendFun_mul, ← mul_apply_eq_comp, ← map_mul, ← mackeyExtendFun_mul]
      simp [mul_assoc]
    · have e' : ¬∃ p : H × Q, (p.1 : G) * s⁻¹ * p.2 = h * g := fun ⟨p, hp⟩ ↦
        e ⟨(h⁻¹ * p.1, p.2), by rw [← inv_mul_eq_iff_eq_mul.2 hp]; simp [mul_assoc]⟩
      rw [mackeyExtendFun_eq_zero φ e, mackeyExtendFun_eq_zero φ e', map_zero]⟩
  map_add' φ ψ := Subtype.ext <| funext_doubleCoset (H := H) (Q := Q) (s := s)
    (fun h q ↦ by simp [mackeyExtendFun_mul]) fun g e ↦ by simp [mackeyExtendFun_eq_zero _ e]
  map_smul' c φ := Subtype.ext <| funext_doubleCoset (H := H) (Q := Q) (s := s)
    (fun h q ↦ by simp [mackeyExtendFun_mul]) fun g e ↦ by simp [mackeyExtendFun_eq_zero _ e]
  isIntertwining' q := LinearMap.ext fun φ ↦ Subtype.ext <|
    funext_doubleCoset (H := H) (Q := Q) (s := s)
      (fun h q' ↦ by
        have e : (h : G) * s⁻¹ * q' * q = h * s⁻¹ * (q' * q : Q) := by simp [mul_assoc]
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, MonoidHom.comp_apply,
          Subgroup.subtype_apply, coe_coind_apply, e, mackeyExtendFun_mul])
      fun g e ↦ by
        have e' : ¬∃ p : H × Q, (p.1 : G) * s⁻¹ * p.2 = g * q := fun ⟨p, hp⟩ ↦
          e ⟨(p.1, p.2 * q⁻¹), by
            rw [Subgroup.coe_mul, ← mul_assoc, hp, Subgroup.coe_inv, mul_inv_cancel_right]⟩
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, MonoidHom.comp_apply,
          Subgroup.subtype_apply, coe_coind_apply, mackeyExtendFun_eq_zero _ e,
          mackeyExtendFun_eq_zero _ e']

variable {σ Q s}

/-- The extension by zero of `φ` takes the value `σ(h) φ(q)` at `h s⁻¹ q`. -/
@[simp]
theorem coindMackeyExtend_apply_mul
    (φ : (σ.mackeyRep Q s).coindV ((mackeySubgroup s H Q).subgroupOf Q).subtype) (h : H) (q : Q) :
    (σ.coindMackeyExtend Q s φ).val (h * s⁻¹ * q) = σ h (φ.val q) :=
  mackeyExtendFun_mul φ h q

/-- The extension by zero vanishes off the double coset `H s⁻¹ Q`. -/
theorem coindMackeyExtend_apply_eq_zero
    (φ : (σ.mackeyRep Q s).coindV ((mackeySubgroup s H Q).subgroupOf Q).subtype) {g : G}
    (hg : ((g⁻¹ : G) : G ⧸ H) ∉ range (mackeyCoset s H Q)) :
    (σ.coindMackeyExtend Q s φ).val g = 0 :=
  mackeyExtendFun_eq_zero φ fun ⟨p, hp⟩ ↦ hg ⟨((p.2⁻¹ : Q) : Q ⧸ _), by
    rw [mackeyCoset_mk, QuotientGroup.eq, ← hp]
    simp [mul_assoc]⟩

/-- Restriction to a double coset undoes extension by zero from it. -/
@[simp]
theorem coindMackeyRes_coindMackeyExtend
    (φ : (σ.mackeyRep Q s).coindV ((mackeySubgroup s H Q).subgroupOf Q).subtype) :
    σ.coindMackeyRes Q s (σ.coindMackeyExtend Q s φ) = φ :=
  Subtype.ext <| funext fun q ↦ by
    simpa using coindMackeyExtend_apply_mul φ 1 q

/-- The support of the extension by zero of `φ` is the image of the support of `φ` in the orbit. -/
theorem coindSupport_coindMackeyExtend
    (φ : (σ.mackeyRep Q s).coindV ((mackeySubgroup s H Q).subgroupOf Q).subtype) :
    coindSupport (σ.coindMackeyExtend Q s φ) = mackeyCoset s H Q '' coindSupport φ := by
  conv_rhs => rw [← coindMackeyRes_coindMackeyExtend φ, coindSupport_coindMackeyRes,
    image_preimage_eq_inter_range]
  refine (inter_eq_left.2 fun t ht ↦ ?_).symm
  by_contra h
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective t
  obtain ⟨g, rfl⟩ := inv_surjective a
  exact coindSupport_mk_inv_mem_iff.1 ht (coindMackeyExtend_apply_eq_zero φ h)

end Coind

section CompactInduction

variable {A G V W : Type*} [Semiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module A W] {H Q : Subgroup G}
  (σ : Representation A H V)

/-- The orbit representations of a smooth representation are smooth. -/
instance isSmooth_mackeyRep [IsSmooth σ] (Q : Subgroup G) (s : G) : IsSmooth (σ.mackeyRep Q s) :=
  IsSmooth.comp (H.continuous_mackeyToH Q s)

/-- **Restriction to a double coset** on compact induction, for `Q` open: it sends `f` to
`q ↦ f (s⁻¹ q)`. -/
def compactInductionMackeyRes (hQ : IsOpen (Q : Set G)) (s : G) :
    IntertwiningMap (σ.compactInduction.toRepresentation.comp Q.subtype)
      (σ.mackeyRep Q s).compactInduction.toRepresentation where
  toFun f := ⟨σ.coindMackeyRes Q s f.val, mem_compactInduction_iff.2
    ⟨(σ.coindMackeyRes Q s).apply_mem_smoothVectors
      ((mem_smoothVectors_comp_subtype_iff _ hQ).2 (mem_compactInduction_iff.1 f.property).1),
    coindSupport_coindMackeyRes f.val ▸ (isClosedEmbedding_mackeyCoset hQ s H).isCompact_preimage
      (mem_compactInduction_iff.1 f.property).2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  isIntertwining' q := LinearMap.ext fun f ↦ Subtype.ext <| by
    simp only [LinearMap.comp_apply, MonoidHom.comp_apply,
      Subrepresentation.coe_toRepresentation_apply]
    exact (σ.coindMackeyRes Q s).isIntertwining _ _ q f.val

/-- **Extension by zero from a double coset** on compact induction, for `Q` open. -/
def compactInductionMackeyExtend (hQ : IsOpen (Q : Set G)) (s : G) :
    (σ.mackeyRep Q s).compactInduction.toRepresentation.IntertwiningMap
      (σ.compactInduction.toRepresentation.comp Q.subtype) where
  toFun φ := ⟨σ.coindMackeyExtend Q s φ.val, mem_compactInduction_iff.2
    ⟨(mem_smoothVectors_comp_subtype_iff _ hQ).1 <|
      (σ.coindMackeyExtend Q s).apply_mem_smoothVectors (mem_compactInduction_iff.1 φ.property).1,
    coindSupport_coindMackeyExtend φ.val ▸
      (mem_compactInduction_iff.1 φ.property).2.image (continuous_mackeyCoset s H Q)⟩⟩
  map_add' φ ψ := Subtype.ext (map_add (σ.coindMackeyExtend Q s) φ.val ψ.val)
  map_smul' c φ := Subtype.ext (map_smul (σ.coindMackeyExtend Q s) c φ.val)
  isIntertwining' q := LinearMap.ext fun φ ↦ Subtype.ext <| by
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, MonoidHom.comp_apply,
      Subrepresentation.coe_toRepresentation_apply]
    exact (σ.coindMackeyExtend Q s).isIntertwining _ _ q φ.val

variable {σ} (hQ : IsOpen (Q : Set G)) {s : G}

@[simp]
theorem coe_compactInductionMackeyRes (f : σ.compactInduction.toSubmodule) :
    (σ.compactInductionMackeyRes hQ s f).val = σ.coindMackeyRes Q s f.val :=
  (rfl)

@[simp]
theorem coe_compactInductionMackeyExtend (φ : (σ.mackeyRep Q s).compactInduction.toSubmodule) :
    (σ.compactInductionMackeyExtend hQ s φ).val = σ.coindMackeyExtend Q s φ.val :=
  (rfl)

section Decomposition

open scoped DirectSum

variable (r : DoubleCoset.Quotient (Q : Set G) (H : Set G) → G)
  (hr : ∀ D, DoubleCoset.mk Q H (r D) = D)

include hr in
omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The orbits attached to different double cosets are disjoint. -/
private theorem eq_of_mem_range_mackeyCoset {D D' : DoubleCoset.Quotient (Q : Set G) (H : Set G)}
    {t : G ⧸ H} (h : t ∈ range (mackeyCoset (r D) H Q)) (h' : t ∈ range (mackeyCoset (r D') H Q)) :
    D = D' := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨v, hv⟩ := h'
  exact congrArg Sigma.fst ((mackeyQuotientEquiv H Q r hr).injective
    (a₁ := ⟨D, u⟩) (a₂ := ⟨D', v⟩) (by simpa using hv.symm))

include hr in
/-- Restriction to one double coset kills the extension by zero from another. -/
private theorem compactInductionMackeyRes_extend_of_ne
    {D D' : DoubleCoset.Quotient (Q : Set G) (H : Set G)} (h : D ≠ D')
    (φ : (σ.mackeyRep Q (r D)).compactInduction.toSubmodule) :
    σ.compactInductionMackeyRes hQ (r D') (σ.compactInductionMackeyExtend hQ (r D) φ) = 0 := by
  refine Subtype.ext (Subtype.ext (funext fun q ↦ ?_))
  exact coindMackeyExtend_apply_eq_zero φ.val fun hD ↦ h <|
    eq_of_mem_range_mackeyCoset r hr hD ⟨((q⁻¹ : Q) : Q ⧸ _), by simp⟩

include hr in
/-- A compact subset of `G ⧸ H` meets only finitely many orbits of the open subgroup `Q`. -/
private theorem finite_setOf_inter_range_mackeyCoset_nonempty (hQ : IsOpen (Q : Set G))
    {S : Set (G ⧸ H)} (hS : IsCompact S) :
    {D : DoubleCoset.Quotient (Q : Set G) (H : Set G) |
      (S ∩ range (mackeyCoset (r D) H Q)).Nonempty}.Finite := by
  obtain ⟨T, hT⟩ := hS.elim_finite_subcover (fun D ↦ range (mackeyCoset (r D) H Q))
    (fun D ↦ (isOpenMap_mackeyCoset hQ (r D) H).isOpen_range) fun t _ ↦ by
      obtain ⟨⟨D, u⟩, rfl⟩ := (mackeyQuotientEquiv H Q r hr).surjective t
      exact mem_iUnion.2 ⟨D, u, (mackeyQuotientEquiv_apply H Q r hr ⟨D, u⟩).symm⟩
  refine T.finite_toSet.subset fun D ⟨t, htS, htD⟩ ↦ ?_
  obtain ⟨D', hD', ht⟩ := mem_iUnion₂.1 (hT htS)
  exact eq_of_mem_range_mackeyCoset r hr htD ht ▸ hD'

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
  rw [hg, f.val.property, f'.val.property]
  exact congrArg _ hD

/-- A vector of compact induction restricts to zero on the double cosets that do not meet its
support. -/
private theorem compactInductionMackeyRes_eq_zero {f : σ.compactInduction.toSubmodule}
    (h : ¬(coindSupport f.val ∩ range (mackeyCoset s H Q)).Nonempty) :
    σ.compactInductionMackeyRes hQ s f = 0 := by
  refine Subtype.ext (Subtype.ext (funext fun q ↦ ?_))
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
      rw [DirectSum.lof_apply]
      exact Subtype.ext (coindMackeyRes_coindMackeyExtend φ.val)
    · rw [compactInductionMackeyRes_extend_of_ne hQ r hr h, DirectSum.lof_eq_of,
        DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]

include hr in
private theorem compactInductionMackeySum_bijective :
    Bijective (compactInductionMackeySum (σ := σ) hQ r) := by
  classical
  refine ⟨fun x y h ↦ DFinsupp.ext fun D ↦ ?_, fun f ↦ ?_⟩
  · rw [← compactInductionMackeyRes_sum hQ r hr x D, h, compactInductionMackeyRes_sum hQ r hr y D]
  · let T := (finite_setOf_inter_range_mackeyCoset_nonempty r hr hQ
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
of `f` at `D` is `q ↦ f (s⁻¹ q)` (`Representation.compactInductionMackeyEquiv_apply`). -/
def compactInductionMackeyEquiv :
    Equiv (σ.compactInduction.toRepresentation.comp Q.subtype)
      (directSum fun D ↦ (σ.mackeyRep Q (r D)).compactInduction.toRepresentation) :=
  (Equiv.mk (.ofBijective (compactInductionMackeySum hQ r).toLinearMap
    (compactInductionMackeySum_bijective hQ r hr))
    (compactInductionMackeySum hQ r).isIntertwining').symm

/-- The component of the Mackey decomposition at a double coset is restriction to it. -/
theorem compactInductionMackeyEquiv_apply_eq (f : σ.compactInduction.toSubmodule)
    (D : DoubleCoset.Quotient (Q : Set G) (H : Set G)) :
    σ.compactInductionMackeyEquiv hQ r hr f D = σ.compactInductionMackeyRes hQ (r D) f := by
  rw [← compactInductionMackeyRes_sum hQ r hr]
  exact congrArg _ ((σ.compactInductionMackeyEquiv hQ r hr).symm_apply_apply f)

/-- The component of `f` at the double coset represented by `s` is `q ↦ f (s⁻¹ q)`. -/
@[simp]
theorem compactInductionMackeyEquiv_apply (f : σ.compactInduction.toSubmodule)
    (D : DoubleCoset.Quotient (Q : Set G) (H : Set G)) (q : Q) :
    (σ.compactInductionMackeyEquiv hQ r hr f D).val.val q = f.val.val ((r D)⁻¹ * q) := by
  rw [compactInductionMackeyEquiv_apply_eq, coe_compactInductionMackeyRes, coindMackeyRes_apply]

open scoped Classical in
/-- The inverse of the Mackey decomposition is extension by zero on each summand. -/
@[simp]
theorem compactInductionMackeyEquiv_symm_lof (D : DoubleCoset.Quotient (Q : Set G) (H : Set G))
    (φ : (σ.mackeyRep Q (r D)).compactInduction.toSubmodule) :
    (σ.compactInductionMackeyEquiv hQ r hr).symm (DirectSum.lof A _
      (fun D ↦ (σ.mackeyRep Q (r D)).compactInduction.toSubmodule) D φ) =
      σ.compactInductionMackeyExtend hQ (r D) φ := by
  have h x : (σ.compactInductionMackeyEquiv hQ r hr).symm x = compactInductionMackeySum hQ r x :=
    rfl
  rw [h, compactInductionMackeySum, IntertwiningMap.directSumToModule_lof]

/-- **Naturality of the Mackey decomposition**: an intertwining map `φ` of inducing representations
acts on each summand through the map of orbit representations given by `φ`. -/
theorem compactInductionMackeyEquiv_compactInductionMap {τ : Representation A H W}
    (φ : σ.IntertwiningMap τ) (f : σ.compactInduction.toSubmodule)
    (D : DoubleCoset.Quotient (Q : Set G) (H : Set G)) :
    τ.compactInductionMackeyEquiv hQ r hr (compactInductionMap φ f) D =
      compactInductionMap (φ.mackeyRepMap Q (r D)) (σ.compactInductionMackeyEquiv hQ r hr f D) := by
  refine Subtype.ext (Subtype.ext (funext fun q ↦ ?_))
  rw [compactInductionMackeyEquiv_apply, compactInductionMap_apply_apply,
    compactInductionMap_apply_apply, compactInductionMackeyEquiv_apply,
    IntertwiningMap.mackeyRepMap_apply]

end Decomposition

end CompactInduction

end Representation
