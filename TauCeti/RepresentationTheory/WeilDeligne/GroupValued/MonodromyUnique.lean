/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
public import TauCeti.NumberTheory.WeilNumber.Weight.IotaDecomposition
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Adjoint
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.PointCentralizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.Representation.Orbit.StableSubspace
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
import TauCeti.RepresentationTheory.Intertwining.MonodromyGrading
import TauCeti.RepresentationTheory.WeilDeligne.Geometric.Basic
import TauCeti.RepresentationTheory.WeilDeligne.Special

/-!
# The monodromy of a pure group-valued parameter is unique

Let `G` be an affine group of finite type over an algebraically closed field `E` of characteristic
zero, with Lie algebra `𝔤`, for example an L-group, and let `φ : W → G(E)` be a homomorphism with
finite inertia image. This file proves that, up to conjugation by the centralizer of `φ`, at most
one `N` completes `φ` to a Weil–Deligne parameter `(φ, N)` whose adjoint composite
`(𝔤, Ad ∘ φ, ad N)` is pure of weight `0`. So a pure parameter is determined up to conjugacy by `φ`.
The conjugating point can be taken in any closed subgroup of `G` whose Lie algebra is `𝔤`, such as
the dual group in an L-group, or the identity component of `G`
(`TauCeti.HopfIdeal.lieSubalgebra_identityComponent`).

Neither reductivity of `G` nor semisimplicity of `φ` is needed. The condition on the adjoint
composite says nothing about the centre of `G`, so the statement applies to reductive groups, whose
parameters can have arbitrary weights on the central characters.

## The proof

Let `C` be the centralizer of `φ`, and let `V` be the space of the `X ∈ 𝔤` with
`Ad(φ(w)) X = q ^ deg w • X` for all `w`. It contains the possible operators `N`, and `C` preserves
it. The weight parts `𝔤ₖ` of `Ad(φ(Φ))`, for a geometric Frobenius lift `Φ`, are stable under
`Ad ∘ φ`, and purity says that they are a monodromy grading of `ad N`. Since `q⁻¹` has weight `-2`,
the space `V` lies in `𝔤₋₂`. So a vector `z ∈ V` is `[N, [N, x]]` for a unique `x ∈ 𝔤₂`. By
uniqueness, `Ad(φ(w))` multiplies `x` by `q ^ (-deg w)`, and therefore fixes `[N, x]`. So `[N, x]`
is in the Lie algebra of `C`, and `[Lie C, N] = V`. The `C`-orbit of `N` is then open in `V`, for
every `N` that occurs, and two such orbits meet.

Only two properties of the weights are used, so the same argument applies to the weights at a single
embedding `ι : E → ℂ`, which measure the absolute values of the eigenvalues under `ι` alone. The
gradings for the two operators are never compared, so they can come from different embeddings.

The field has to be algebraically closed. For `G = SL₂` over `ℚ` and `q = 4`, let `φ` be trivial on
inertia with `φ(Φ) = diag(2, 1/2)`. Then `N = E₂₁` and `N' = 2 E₂₁` both give pure parameters, but
the centralizer of `φ` is the diagonal torus, and `diag(t, t⁻¹)` multiplies `E₂₁` by `t⁻²`.

Finiteness of the inertia image is needed too. Let `W` be the discrete group `ℤ[1/q] ⋊ ⟨Φ⟩`, in
which `Φ` has degree `-1` and conjugation by `Φ` divides `ℤ[1/q]` by `q`. Let
`φ(Φ) = diag(√q, 1/√q)` in `SL₂(E)`, and let `x ∈ ℤ[1/q]` act by `exp(x E₂₁)`. Then `E₂₁` and
`2 E₂₁` both give pure parameters, but they are not conjugate under the centralizer of `φ`, which is
`{±1}`.

## Main results

* `TauCeti.GroupWeilDeligneParameter.exists_conj_eq_of_isMonodromyGrading`: uniqueness of the
  operators `N` for which `ad N` has a suitable `Ad ∘ φ`-stable monodromy grading.
* `TauCeti.GroupWeilDeligneParameter.exists_conj_eq_of_isPure_adjointComp`: uniqueness of `N` if the
  adjoint composites are pure of weight `0`.
* `TauCeti.GroupWeilDeligneParameter.exists_conj_eq_of_isMonodromyGrading_iotaWeightPart`: the same
  for the weights at one embedding `E → ℂ` for each operator. The variant with the suffix
  `_of_le_comap` allows an infinite inertia image and assumes instead that the weight parts are
  stable.
* `TauCeti.GroupWeilDeligneParameter.exists_conj_eq_iff_of_isPure_adjointComp` and
  `TauCeti.GroupWeilDeligneParameter.IsPure.exists_conj_eq_iff`: two such parameters are conjugate
  exactly when their homomorphisms are.

## References

* W. T. Gan, M. Harris, W. Sawin, *Local parameters of supercuspidal representations*, §3.1,
  Lemma 3.5. The proof there uses the neutral elements of `sl₂` triples; here the orbit argument is
  applied to the weight grading directly.
* R. Taylor, T. Yoshida, *Compatibility of local and global Langlands correspondences*, J. Amer.
  Math. Soc. 20 (2007), Lemma 1.4 (4), for `GLₙ`.
* B. Kostant, *The principal three-dimensional subgroup and the Betti numbers of a complex simple
  Lie group*, Amer. J. Math. **81** (1959), 973–1032, §4.
-/

public section

namespace TauCeti.GroupWeilDeligneParameter

open WithConv

universe u

attribute [local instance] Derivation.adjointComodule

variable {E H : Type u} {W : Type*} [Field E] [Group W] [TopologicalSpace W]
  [SeparatelyContinuousMul W] [CommRing H] [HopfAlgebra E H] [Algebra.FiniteType E H]
  {deg : W →* Multiplicative ℤ} {q : ℕ} {D D' : GroupWeilDeligneParameter E W H deg q}
  {J : HopfIdeal E H}

omit [TopologicalSpace W] [SeparatelyContinuousMul W] in
variable (E) in
/-- The scalars `q ^ deg w` are the values of a character of `W`, or one of them is zero. -/
private theorem exists_units_eq_or_exists_eq_zero (deg : W →* Multiplicative ℤ) (q : ℕ) :
    (∃ χ : W →* Eˣ, ∀ w, (χ w : E) = (q : E) ^ (deg w).toAdd) ∨
      ∃ w, (q : E) ^ (deg w).toAdd = 0 := by
  by_cases hq : (q : E) = 0
  · by_cases hw : ∃ w, (deg w).toAdd ≠ 0
    · exact .inr (hw.imp fun w hw ↦ by rw [hq, zero_zpow _ hw])
    · push Not at hw
      exact .inl ⟨1, fun w ↦ by simp [hw w]⟩
  · exact .inl ⟨WeilDeligneParameter.omega deg hq, WeilDeligneParameter.coe_omega_apply hq⟩

/-- Let `z` be a vector of degree `-2` of an `Ad ∘ φ`-stable monodromy grading of `ad N` centred at
`0`, on which `Ad ∘ φ` acts by the same character as on `N`. Then the differentiated adjoint action
of the centralizer of `φ` carries `N` to `z`. -/
private theorem exists_mem_lieSubalgebra_differential_eq {χ : W →* Eˣ}
    (hχ : ∀ w, (χ w : E) = (q : E) ^ (deg w).toAdd)
    {G : ℤ → Submodule E (Module.Dual E (Bialgebra.CotangentSpace E H))}
    (hG : ∀ k w, G k ≤ (G k).comap (D.adjointComp.r w))
    (h : D.adjointComp.N.IsMonodromyGrading 0 G) (hJ : J.lieSubalgebra (B := E) = ⊤)
    {z : Module.Dual E (Bialgebra.CotangentSpace E H)} (hz : z ∈ G (-2))
    (hw : ∀ w, D.adjointComp.r w z = (q : E) ^ (deg w).toAdd • z) :
    ∃ d ∈ (J ⊔ HopfIdeal.pointCentralizer (Set.range D.φ)).lieSubalgebra (B := E),
      Comodule.differential (R := E) (H := H) d (Derivation.cotangentDualLieEquiv.symm D.N) =
        z := by
  -- `z = ⁅N, y⁆` for a vector `y` fixed by `Ad ∘ φ`, that is, a tangent vector of the centralizer.
  obtain ⟨y, -, hyz, hy⟩ := Representation.exists_apply_eq_of_isMonodromyGrading
    (χ := χ) (ψ := fun w ↦ (q : E) ^ (deg w).toAdd)
    (fun w ↦ by simpa only [hχ] using D.adjointComp.r_mul_N w) hG h 1 (by simpa using hz) hw
  have hy' (w : W) : D.adjointComp.r w y = y := by
    rw [hy, ← hχ, Units.inv_mul, one_smul]
  refine ⟨Derivation.cotangentDualLieEquiv (-y), ?_, ?_⟩
  · rw [HopfIdeal.mem_lieSubalgebra_sup_iff, hJ, HopfIdeal.mem_lieSubalgebra_pointCentralizer_iff]
    refine ⟨LieSubalgebra.mem_top _, ?_⟩
    rintro _ ⟨w, rfl⟩
    rw [Derivation.cotangentDualLieEquiv_apply,
      ← Derivation.cotangentLinearEquiv_basePointsRepresentation, ← adjointComp_r_apply, map_neg,
      hy']
  · rw [Derivation.differential_adjointComodule, LieEquiv.symm_apply_apply, neg_lie, lie_skew,
      ← adjointComp_N_apply, hyz]

variable [IsAlgClosed E]

/-- **Uniqueness of the monodromy with a stable grading.** Let `D = (φ, N)` and `D' = (φ, N')` be
parameters with the same `φ`, and let `G` and `G'` be gradings of the Lie algebra, stable under
`Ad ∘ φ`, that are monodromy gradings centred at `0` of `ad N` and `ad N'`. Suppose that `G (-2)`
and `G' (-2)` contain every vector on which `Ad ∘ φ` acts by the character `w ↦ q ^ deg w`. Then a
point of the group conjugates `D` to `D'`. It can be taken in any closed subgroup with the full Lie
algebra. The two gradings need not agree. -/
theorem exists_conj_eq_of_isMonodromyGrading [CharZero E] (hφ : D'.φ = D.φ)
    {G G' : ℤ → Submodule E (Module.Dual E (Bialgebra.CotangentSpace E H))}
    (hG : ∀ k w, G k ≤ (G k).comap (D.adjointComp.r w))
    (hG' : ∀ k w, G' k ≤ (G' k).comap (D'.adjointComp.r w))
    (hle : ∀ x, (∀ w, D.adjointComp.r w x = (q : E) ^ (deg w).toAdd • x) → x ∈ G (-2))
    (hle' : ∀ x, (∀ w, D'.adjointComp.r w x = (q : E) ^ (deg w).toAdd • x) → x ∈ G' (-2))
    (h : D.adjointComp.N.IsMonodromyGrading 0 G) (h' : D'.adjointComp.N.IsMonodromyGrading 0 G')
    (hJ : J.lieSubalgebra (B := E) = ⊤) :
    ∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup (.of E H) J (CommAlgCat.of E E),
      D.conj g = D' := by
  have hr : D'.adjointComp.r = D.adjointComp.r := adjointComp_r_congr hφ
  obtain ⟨χ, hχ⟩ | ⟨w, hw⟩ := exists_units_eq_or_exists_eq_zero E deg q
  swap
  · -- If some `q ^ deg w` is zero, both monodromy operators are zero.
    have h₀ := D.adjointComp_r_apply_symm_N w
    have h₁ := D'.adjointComp_r_apply_symm_N w
    rw [hw, zero_smul] at h₀ h₁
    rw [hr, ← h₀] at h₁
    refine ⟨1, one_mem _, ?_⟩
    rw [conj_one]
    exact GroupWeilDeligneParameter.ext hφ.symm (Derivation.cotangentDualLieEquiv.symm.injective
      ((D.adjointComp.r.apply_bijective w).injective h₁.symm))
  -- The space `V` on which `Ad ∘ φ` acts as on `N` contains both monodromy operators, and the
  -- points of the centralizer `K` of `φ` preserve it.
  let V : Submodule E (Module.Dual E (Bialgebra.CotangentSpace E H)) :=
    ⨅ w, Module.End.eigenspace (D.adjointComp.r w) ((q : E) ^ (deg w).toAdd)
  have hV {x} : x ∈ V ↔ ∀ w, D.adjointComp.r w x = (q : E) ^ (deg w).toAdd • x := by
    simp only [V, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  let K := J ⊔ HopfIdeal.pointCentralizer (Set.range D.φ)
  have hK {g : WithConv (H →ₐ[E] E)}
      (hg : g ∈ CommHopfAlgCat.quotientPointsSubgroup (.of E H) K (CommAlgCat.of E E)) :
      g ∈ CommHopfAlgCat.quotientPointsSubgroup (.of E H) J (CommAlgCat.of E E) ∧
        ∀ w, D.φ w * g = g * D.φ w := by
    rwa [CommHopfAlgCat.quotientPointsSubgroup_sup, Subgroup.mem_inf,
      HopfIdeal.quotientPointsSubgroup_pointCentralizer, Subgroup.mem_centralizer_iff,
      Set.forall_mem_range] at hg
  obtain ⟨g, hg, hgN⟩ := Comodule.exists_mem_quotientPointsSubgroup_basePointsRepresentation_eq K V
    (fun g hg x hx ↦ hV.2 fun w ↦ by
      have hx := hV.1 hx w
      rw [adjointComp_r_apply] at hx ⊢
      rw [← mul_apply_eq_comp, ← map_mul, (hK hg).2, map_mul, mul_apply_eq_comp, hx,
        map_smul])
    (hV.2 D.adjointComp_r_apply_symm_N) (hV.2 (hr ▸ D'.adjointComp_r_apply_symm_N))
    (fun z hz ↦ exists_mem_lieSubalgebra_differential_eq hχ hG h hJ (hle z (hV.1 hz)) (hV.1 hz))
    (fun z hz ↦ by
      simpa only [hφ] using exists_mem_lieSubalgebra_differential_eq hχ hG' h' hJ
        (hle' z (hr ▸ hV.1 hz)) (hr ▸ hV.1 hz))
  refine ⟨g, (hK hg).1, GroupWeilDeligneParameter.ext (MonoidHom.ext fun w ↦ ?_) ?_⟩
  · rw [conj_φ, ← (hK hg).2, mul_inv_cancel_right, hφ]
  · rw [Derivation.basePointsRepresentation_cotangentDualLieEquiv_symm, ← conj_N] at hgN
    exact Derivation.cotangentDualLieEquiv.symm.injective hgN

variable {Φ : W}

/-- **The monodromy of a parameter with pure adjoint composite is unique.** Let `D = (φ, N)` and
`D' = (φ, N')` be parameters with the same `φ`, with finite inertia image, whose adjoint composites
are pure of weight `0`, and suppose that the group `W` has a geometric Frobenius lift `Φ`. Then a
point of the group conjugates `D` to `D'`. It can be taken in any closed subgroup with the full Lie
algebra, such as the dual group in an L-group. The homomorphism `φ` need not be semisimple. -/
theorem exists_conj_eq_of_isPure_adjointComp [Algebra ℚ E] (h : D.adjointComp.IsPure 0)
    (h' : D'.adjointComp.IsPure 0) (hφ : D'.φ = D.φ) (hI : (D.φ '' (deg.ker : Set W)).Finite)
    (hΦ : deg Φ = Multiplicative.ofAdd (-1)) (hJ : J.lieSubalgebra (B := E) = ⊤) :
    ∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup (.of E H) J (CommAlgCat.of E E),
      D.conj g = D' := by
  have := algebraRat.charZero E
  rcases subsingleton_or_nontrivial (Module.Dual E (Bialgebra.CotangentSpace E H)) with _ | _
  · -- If the Lie algebra is zero, both monodromy operators are zero.
    refine ⟨1, one_mem _, ?_⟩
    rw [conj_one]
    exact GroupWeilDeligneParameter.ext hφ.symm
      ((Derivation.cotangentDualLieEquiv (R := E) (H := H)).symm.injective (Subsingleton.elim _ _))
  have hr : D'.adjointComp.r = D.adjointComp.r := adjointComp_r_congr hφ
  have hG (k : ℤ) (w : W) := Representation.weightPart_apply_le_comap_of_finite_image_ker
    (q := q) (finite_image_adjointComp_r_ker hI) Φ w k
  have hle (x) (hx : ∀ w, D.adjointComp.r w x = (q : E) ^ (deg w).toAdd • x) :=
    mem_weightPart_neg_two_of_apply_eq_inv_smul (h.one_lt hΦ) (F := D.adjointComp.r Φ) (x := x)
      (by rw [hx, hΦ, toAdd_ofAdd, zpow_neg_one])
  exact exists_conj_eq_of_isMonodromyGrading hφ hG (hr ▸ hG) hle (hr ▸ hle)
    (h.isMonodromyGrading hΦ) (hr ▸ h'.isMonodromyGrading hΦ) hJ

/-- **The monodromy is unique for stable weight parts at embeddings.** This is
`TauCeti.GroupWeilDeligneParameter.exists_conj_eq_of_isMonodromyGrading_iotaWeightPart` with the
finiteness of the inertia image replaced by its consequence that the `ι`-weight parts and the
`ι'`-weight parts of `Ad(φ(Φ))` at the integers are stable under `Ad ∘ φ`. -/
theorem exists_conj_eq_of_isMonodromyGrading_iotaWeightPart_of_le_comap (ι ι' : E →+* ℂ)
    (hq : q ≠ 1)
    (h : D.adjointComp.N.IsMonodromyGrading 0
      fun k ↦ iotaWeightPart ι (q : ℝ) (k : ℝ) (D.adjointComp.r Φ))
    (h' : D'.adjointComp.N.IsMonodromyGrading 0
      fun k ↦ iotaWeightPart ι' (q : ℝ) (k : ℝ) (D'.adjointComp.r Φ))
    (hφ : D'.φ = D.φ)
    (hG : ∀ (k : ℤ) w, iotaWeightPart ι (q : ℝ) (k : ℝ) (D.adjointComp.r Φ) ≤
      (iotaWeightPart ι (q : ℝ) (k : ℝ) (D.adjointComp.r Φ)).comap (D.adjointComp.r w))
    (hG' : ∀ (k : ℤ) w, iotaWeightPart ι' (q : ℝ) (k : ℝ) (D'.adjointComp.r Φ) ≤
      (iotaWeightPart ι' (q : ℝ) (k : ℝ) (D'.adjointComp.r Φ)).comap (D'.adjointComp.r w))
    (hΦ : deg Φ = Multiplicative.ofAdd (-1)) (hJ : J.lieSubalgebra (B := E) = ⊤) :
    ∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup (.of E H) J (CommAlgCat.of E E),
      D.conj g = D' := by
  have := ι.charZero
  have hle (D₀ : GroupWeilDeligneParameter E W H deg q) (κ : E →+* ℂ) (x)
      (hx : ∀ w, D₀.adjointComp.r w x = (q : E) ^ (deg w).toAdd • x) :=
    mem_iotaWeightPart_neg_two_of_apply_eq_inv_smul (ι := κ) hq
      (D₀.adjointComp.r.apply_bijective Φ).injective (by rw [hx, hΦ, toAdd_ofAdd, zpow_neg_one])
  exact exists_conj_eq_of_isMonodromyGrading hφ hG hG' (hle D ι) (hle D' ι') h h' hJ

/-- **The monodromy is unique for weights at embeddings.** Let `ι` and `ι'` be field embeddings of
`E` in `ℂ`, let `q ≠ 1`, and let `D = (φ, N)` and `D' = (φ, N')` be parameters with the same `φ`,
with finite inertia image. Suppose that, for a geometric Frobenius lift `Φ`, the `ι`-weight parts of
`Ad(φ(Φ))` form a monodromy grading centred at `0` of `ad N`: all `ι`-weights of `Ad(φ(Φ))` are
integers, and the `j`-th power of `ad N` maps the part of weight `j` isomorphically onto that of
weight `-j`. Suppose the same for `ι'` and `ad N'`. Then a point of the group conjugates `D` to
`D'`, and it can be taken in any closed subgroup with the full Lie algebra. The eigenvalues need not
be algebraic, and the embeddings need not agree. For `q = 1` all weights are `0`, and the statement
fails for the additive group and trivial `φ`. -/
theorem exists_conj_eq_of_isMonodromyGrading_iotaWeightPart (ι ι' : E →+* ℂ) (hq : q ≠ 1)
    (h : D.adjointComp.N.IsMonodromyGrading 0
      fun k ↦ iotaWeightPart ι (q : ℝ) (k : ℝ) (D.adjointComp.r Φ))
    (h' : D'.adjointComp.N.IsMonodromyGrading 0
      fun k ↦ iotaWeightPart ι' (q : ℝ) (k : ℝ) (D'.adjointComp.r Φ))
    (hφ : D'.φ = D.φ) (hI : (D.φ '' (deg.ker : Set W)).Finite)
    (hΦ : deg Φ = Multiplicative.ofAdd (-1)) (hJ : J.lieSubalgebra (B := E) = ⊤) :
    ∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup (.of E H) J (CommAlgCat.of E E),
      D.conj g = D' := by
  have hG (D₀ : GroupWeilDeligneParameter E W H deg q) (hD₀ : (D₀.φ '' (deg.ker : Set W)).Finite)
      (κ : E →+* ℂ) (k : ℤ) (w : W) :=
    Representation.iotaWeightPart_apply_le_comap_of_finite_image_ker (ι := κ) (x := Φ)
      (finite_image_adjointComp_r_ker hD₀) (IsAlgClosed.splits _) w q k
  exact exists_conj_eq_of_isMonodromyGrading_iotaWeightPart_of_le_comap ι ι' hq h h' hφ
    (hG D hI ι) (hG D' (hφ ▸ hI) ι') hΦ hJ

/-- **A parameter with pure adjoint composite is determined by its Weil part.** For two parameters
with finite inertia image whose adjoint composites are pure of weight `0`, a closed subgroup with
the full Lie algebra contains a point that conjugates one parameter to the other exactly when it
contains a point that conjugates one homomorphism to the other. -/
theorem exists_conj_eq_iff_of_isPure_adjointComp [Algebra ℚ E] (h : D.adjointComp.IsPure 0)
    (h' : D'.adjointComp.IsPure 0) (hI : (D.φ '' (deg.ker : Set W)).Finite)
    (hΦ : deg Φ = Multiplicative.ofAdd (-1)) (hJ : J.lieSubalgebra (B := E) = ⊤) :
    (∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup (.of E H) J (CommAlgCat.of E E),
      D.conj g = D') ↔
    ∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup (.of E H) J (CommAlgCat.of E E),
      ∀ w, D'.φ w = g * D.φ w * g⁻¹ :=
  exists_conj_eq_iff_of_forall_conj fun g _ hφ ↦ exists_conj_eq_of_isPure_adjointComp
    ((isPure_adjointComp_conj_iff D g).2 h) h' hφ (finite_image_conj_φ_ker hI g) hΦ hJ

/-- **A pure parameter with values in an affine group is determined by its Weil part.** Two pure
parameters with finite inertia image are conjugate by a point of a closed subgroup with the full Lie
algebra exactly when their homomorphisms are. -/
theorem IsPure.exists_conj_eq_iff [Algebra ℚ E] (h : D.IsPure) (h' : D'.IsPure)
    (hI : (D.φ '' (deg.ker : Set W)).Finite) (hΦ : deg Φ = Multiplicative.ofAdd (-1))
    (hJ : J.lieSubalgebra (B := E) = ⊤) :
    (∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup (.of E H) J (CommAlgCat.of E E),
      D.conj g = D') ↔
    ∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup (.of E H) J (CommAlgCat.of E E),
      ∀ w, D'.φ w = g * D.φ w * g⁻¹ :=
  exists_conj_eq_iff_of_isPure_adjointComp h.isPure_adjointComp h'.isPure_adjointComp hI hΦ hJ

end TauCeti.GroupWeilDeligneParameter
