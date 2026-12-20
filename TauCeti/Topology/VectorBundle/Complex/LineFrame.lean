/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Circle.Degree.BoundaryExtension
public import TauCeti.Topology.VectorBundle.Complex.TorusClutching
import TauCeti.Topology.UnitInterval.Basic
import TauCeti.Topology.VectorBundle.Smul
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Frames of complex line bundles from vanishing clutching numbers

Let `E` be a complex vector bundle over a space `X` whose model fibre `F` is a complex line,
`dim_ℂ F = 1`. Along a map `u : I² → X` of the square, a boundary frame `τ` of `E`, continuous on
the boundary `∂I²`, extends to a frame continuous on the whole square exactly when its relative
clutching number `TauCeti.relativeClutchingNumber u τ` is `0`
(`TauCeti.relativeClutchingNumber_eq_zero_iff_of_finrank_eq_one`). One direction holds in every
rank (`TauCeti.relativeClutchingNumber_eq_zero_of_continuous`). For a line the converse holds as
well, because an automorphism of a complex line is multiplication by its determinant, and the
group of nonzero complex numbers is detected by the degree of the normalized determinant.

Explicitly, let `φ` be a frame continuous on the whole square. On `∂I²` the boundary frame is
`τ = φ ∘ c` for the continuous nonvanishing function `c = det (φ⁻¹ ∘ τ)`, and the relative
clutching number is the degree of `c / |c|` around `∂I²`. When this degree is `0`, `c / |c|`
has a lift through `Circle.exp` continuous on the whole square
(`TauCeti.exists_continuous_lift_of_squareBoundaryDegree_eq_zero`), and `log |c|` extends from
`∂I²` by the Tietze extension theorem. Their exponentials give a continuous nonvanishing extension
`a` of `c`, and `φ ∘ a` is the required frame.

**Tori.** A map `u` of the square that agrees on opposite edges is a map of the torus, and its torus
clutching number `TauCeti.torusClutchingNumber F E u` is the first Chern number of the pulled-back
line on the torus. It is the relative clutching number of a torus frame, which takes the same values
on opposite edges, so when it is `0` the torus frame extends to a frame over the whole square that
still takes the same values on opposite edges: a nowhere vanishing continuous section of the line
over the torus. So a complex line along a map of the torus has such a frame exactly when its
torus clutching number is `0` (`TauCeti.torusClutchingNumber_eq_zero_iff_of_finrank_eq_one`): a
complex line over the torus is trivial exactly when its first Chern number vanishes. This is how
the normal line of an embedded square-zero torus in an almost complex four-manifold is framed, so
that its normal Cauchy–Riemann operator can be written on the trivial line over the torus.

**Lines over a torus.** If `X` itself is a torus glued from the square by `u`, that is, `u` is a
quotient map identifying exactly the points whose coordinates differ by integers (for instance
`Module.Basis.cubeToQuotient` for a lattice torus `E ⧸ Λ`), every section of `E` along `u` that
is continuous on the square and takes the same values on opposite edges descends to a continuous
section over `X` (`TauCeti.exists_continuous_section_apply_eq`). In particular such a frame
descends to `X`: a complex line over the torus `X` with torus clutching number `0` has a continuous
nowhere vanishing section
(`TauCeti.exists_continuous_forall_ne_zero_of_torusClutchingNumber_eq_zero`). Conversely, a
continuous nowhere vanishing section over any `X` frames the line along every map of the square, so
the torus clutching number vanishes along every map of the torus
(`TauCeti.torusClutchingNumber_eq_zero_of_continuous_ne_zero`).

## Main results

* `TauCeti.exists_continuous_frame_eqOn_of_relativeClutchingNumber_eq_zero`: a boundary frame of a
  line bundle along the square with relative clutching number `0` extends to a continuous frame.
* `TauCeti.relativeClutchingNumber_eq_zero_iff_of_finrank_eq_one`: the resulting characterization.
* `TauCeti.exists_continuous_frame_of_torusClutchingNumber_eq_zero`: a line bundle along a map of
  the torus with torus clutching number `0` has a continuous frame over the square taking the same
  values on opposite edges.
* `TauCeti.torusClutchingNumber_eq_zero_iff_of_finrank_eq_one`: the resulting characterization.
* `TauCeti.exists_continuous_section_apply_eq`: a section along the square that agrees on opposite
  edges descends to a continuous section over the torus glued from the square.
* `TauCeti.exists_continuous_forall_ne_zero_of_torusClutchingNumber_eq_zero`: a line bundle over a
  torus glued from the square, with torus clutching number `0`, has a continuous nowhere vanishing
  section.
* `TauCeti.torusClutchingNumber_eq_zero_of_continuous_ne_zero`: a line bundle with a continuous
  nowhere vanishing section has torus clutching number `0` along every map of the square.
* `TauCeti.torusClutchingNumber_eq_zero_iff_exists_continuous_forall_ne_zero`: the resulting
  characterization over a torus glued from the square.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS (2012),
  Appendix C.1 (the first Chern number of a bundle over a closed surface by clutching).
* A. Hatcher, *Vector Bundles and K-Theory*, Section 1.2 (clutching functions classify bundles
  over spheres).
-/

public section

noncomputable section

open Bundle Module Set
open scoped unitInterval

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℂ (E x)]

/-! ### Boundary frames along the square -/

/-- **Boundary frames of lines with relative clutching number zero extend.** Let `E` be a complex
line bundle, `dim_ℂ F = 1`, and `τ` a boundary frame of `E` along a map `u` of the square,
continuous on the boundary `∂I²`. If its relative clutching number is `0`, there is a frame `Ψ`
of `E` along `u` continuous on the whole square and equal to `τ` on `∂I²`. -/
theorem exists_continuous_frame_eqOn_of_relativeClutchingNumber_eq_zero
    (hF : finrank ℂ F = 1) {u : C(Fin 2 → I, X)} {τ : ∀ y, F ≃L[ℂ] E (u y)}
    (hτ : ContinuousOn (fun q : (Fin 2 → I) × F ↦ TotalSpace.mk' F (u q.1) (τ q.1 q.2))
      (Cube.boundary (Fin 2) ×ˢ univ))
    (h₀ : relativeClutchingNumber u τ = 0) :
    ∃ Ψ : ∀ y, F ≃L[ℂ] E (u y),
      (Continuous fun q : (Fin 2 → I) × F ↦ TotalSpace.mk' F (u q.1) (Ψ q.1 q.2)) ∧
        ∀ y ∈ Cube.boundary (Fin 2), Ψ y = τ y := by
  obtain ⟨φ, hφ⟩ := exists_continuous_frame (𝕜 := ℂ) (F := F) (E := E) (map_continuous u)
  -- The transition `g = φ⁻¹ ∘ τ` along the boundary, and its determinant `c`.
  set g : (Fin 2 → I) → F ≃L[ℂ] F := fun y ↦ (τ y).trans (φ y).symm
  set c : (Fin 2 → I) → ℂ := fun y ↦ LinearMap.det ((g y).toLinearEquiv : F →ₗ[ℂ] F)
  have hc₀ (y : Fin 2 → I) : c y ≠ 0 := (g y).toLinearEquiv.isUnit_det'.ne_zero
  -- On a line every automorphism is multiplication by its determinant.
  have hgc (y : Fin 2 → I) (v : F) : g y v = c y • v := by
    obtain ⟨a, ha, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hF
      ((g y).toLinearEquiv : F →ₗ[ℂ] F)
    simp only [c, ha, LinearMap.det_smul, LinearMap.det_id, hF, pow_one, mul_one]
    simpa using LinearMap.congr_fun ha v
  have hgcont : ContinuousOn (fun y ↦ (g y : F →L[ℂ] F)) (Cube.boundary (Fin 2)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hval : Continuous fun q : Cube.boundary (Fin 2) × F ↦ ((q.1 : Fin 2 → I), q.2) :=
      (continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd
    exact continuous_trans_symm_of_continuous_frame (f := fun y : Cube.boundary (Fin 2) ↦ u y)
      (hτ.comp_continuous hval fun q ↦ ⟨q.1.property, mem_univ _⟩) (hφ.comp hval)
  have hcc : ContinuousOn c (Cube.boundary (Fin 2)) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn hgcont
  -- The direction `c / |c|` has degree `0`, so it lifts through `Circle.exp` over the square.
  have hdeg : squareBoundaryDegree (fun y ↦ (g y).normalizedDet) = 0 :=
    (relativeClutchingNumber_eq_squareBoundaryDegree u τ hφ).symm.trans h₀
  obtain ⟨θ, hθ⟩ := exists_continuous_lift_of_squareBoundaryDegree_eq_zero hgcont.normalizedDet hdeg
  -- The logarithm of the modulus `|c|` extends from the boundary by the Tietze extension theorem.
  obtain ⟨ρ, hρ⟩ := ContinuousMap.exists_restrict_eq Cube.isClosed_boundary
    ⟨_, (hcc.norm.log fun y _ ↦ norm_ne_zero_iff.2 (hc₀ y)).domRestrict⟩
  have hρ' (y) (hy : y ∈ Cube.boundary (Fin 2)) : ρ y = Real.log ‖c y‖ := by
    simpa using DFunLike.congr_fun hρ ⟨y, hy⟩
  -- The extension `a = exp ρ · exp (i θ)` of `c`, and the frame `φ ∘ a`.
  set a : (Fin 2 → I) → ℂ := fun y ↦ (Real.exp (ρ y) : ℂ) * (Circle.exp (θ y) : ℂ)
  have ha₀ (y : Fin 2 → I) : a y ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (Circle.coe_ne_zero _)
  have hac (y) (hy : y ∈ Cube.boundary (Fin 2)) : a y = c y := by
    simp only [a, c]
    rw [ContinuousLinearEquiv.det_eq_norm_mul_normalizedDet (g y)]
    simp only [hρ' y hy, Real.exp_log (norm_pos_iff.2 (hc₀ y)), hθ y hy]
    rfl
  set Ψ : ∀ y, F ≃L[ℂ] E (u y) := fun y ↦
    (LinearEquiv.smulOfNeZero ℂ F (a y) (ha₀ y)).toContinuousLinearEquiv.trans (φ y)
  have hΨ (y : Fin 2 → I) (v : F) : Ψ y v = φ y (a y • v) := by simp [Ψ]
  refine ⟨Ψ, ?_, fun y hy ↦ ContinuousLinearEquiv.ext <| funext fun v ↦ ?_⟩
  · have ha : Continuous a := by fun_prop
    exact (hφ.comp (continuous_fst.prodMk ((ha.comp continuous_fst).smul continuous_snd))).congr
      fun q ↦ (congrArg (TotalSpace.mk' F (u q.1)) (hΨ q.1 q.2)).symm
  · -- On the boundary `τ = φ ∘ g` and `g` is multiplication by `c = a`.
    have hτv : τ y v = φ y (g y v) := by simp [g]
    rw [hΨ, hτv, hgc, hac y hy]

/-- **Relative clutching numbers of lines.** For a complex line bundle `E`, `dim_ℂ F = 1`, a
boundary frame `τ` along a map `u` of the square, continuous on the boundary `∂I²`, has relative
clutching number `0` exactly when it agrees on `∂I²` with a frame continuous on the whole square. -/
theorem relativeClutchingNumber_eq_zero_iff_of_finrank_eq_one (hF : finrank ℂ F = 1)
    {u : C(Fin 2 → I, X)} {τ : ∀ y, F ≃L[ℂ] E (u y)}
    (hτ : ContinuousOn (fun q : (Fin 2 → I) × F ↦ TotalSpace.mk' F (u q.1) (τ q.1 q.2))
      (Cube.boundary (Fin 2) ×ˢ univ)) :
    relativeClutchingNumber u τ = 0 ↔
      ∃ Ψ : ∀ y, F ≃L[ℂ] E (u y),
        (Continuous fun q : (Fin 2 → I) × F ↦ TotalSpace.mk' F (u q.1) (Ψ q.1 q.2)) ∧
          ∀ y ∈ Cube.boundary (Fin 2), Ψ y = τ y := by
  refine ⟨exists_continuous_frame_eqOn_of_relativeClutchingNumber_eq_zero hF hτ,
    fun ⟨Ψ, hΨc, hΨ⟩ ↦ ?_⟩
  rw [← relativeClutchingNumber_congr u hΨ]
  exact relativeClutchingNumber_eq_zero_of_continuous u hΨc

/-! ### Frames along maps of the torus -/

/-- **Lines over the torus with clutching number zero are trivial.** Let `E` be a complex line
bundle, `dim_ℂ F = 1`, and `u` a map of the square that agrees on opposite edges, so that it is a
map of the torus. If the torus clutching number of `E` along `u` is `0`, then `E` has a frame `Ψ`
along `u`, continuous on the whole square, that takes the same values on opposite edges: a
trivialization of the pulled-back line over the torus. -/
theorem exists_continuous_frame_of_torusClutchingNumber_eq_zero (hF : finrank ℂ F = 1)
    {u : C(Fin 2 → I, X)} (hR : ∀ t, u ![1, t] = u ![0, t]) (hT : ∀ s, u ![s, 1] = u ![s, 0])
    (h₀ : torusClutchingNumber F E u = 0) :
    ∃ Ψ : ∀ y, F ≃L[ℂ] E (u y),
      (Continuous fun q : (Fin 2 → I) × F ↦ TotalSpace.mk' F (u q.1) (Ψ q.1 q.2)) ∧
        (∀ t v, TotalSpace.mk' F (u ![1, t]) (Ψ ![1, t] v) =
          TotalSpace.mk' F (u ![0, t]) (Ψ ![0, t] v)) ∧
        ∀ s v, TotalSpace.mk' F (u ![s, 1]) (Ψ ![s, 1] v) =
          TotalSpace.mk' F (u ![s, 0]) (Ψ ![s, 0] v) := by
  obtain ⟨τ, hτ⟩ := exists_isTorusFrame (F := F) (E := E) u hR hT
  rw [hτ.torusClutchingNumber_eq] at h₀
  -- Extend the torus frame over the square; on the boundary it still agrees on opposite edges.
  obtain ⟨Ψ, hΨc, hΨ⟩ :=
    exists_continuous_frame_eqOn_of_relativeClutchingNumber_eq_zero hF hτ.continuousOn h₀
  refine ⟨Ψ, hΨc, fun t v ↦ ?_, fun s v ↦ ?_⟩
  · rw [hΨ _ ⟨0, Or.inr rfl⟩, hΨ _ ⟨0, Or.inl rfl⟩]
    exact hτ.right_eq_left t v
  · rw [hΨ _ ⟨1, Or.inr rfl⟩, hΨ _ ⟨1, Or.inl rfl⟩]
    exact hτ.top_eq_bottom s v

/-- **Torus clutching numbers of lines.** For a complex line bundle `E`, `dim_ℂ F = 1`, and a map
`u` of the square that agrees on opposite edges, the torus clutching number of `E` along `u` is
`0` exactly when `E` has a frame along `u`, continuous on the whole square, that takes the same
values on opposite edges. -/
theorem torusClutchingNumber_eq_zero_iff_of_finrank_eq_one (hF : finrank ℂ F = 1)
    {u : C(Fin 2 → I, X)} (hR : ∀ t, u ![1, t] = u ![0, t]) (hT : ∀ s, u ![s, 1] = u ![s, 0]) :
    torusClutchingNumber F E u = 0 ↔
      ∃ Ψ : ∀ y, F ≃L[ℂ] E (u y),
        (Continuous fun q : (Fin 2 → I) × F ↦ TotalSpace.mk' F (u q.1) (Ψ q.1 q.2)) ∧
          (∀ t v, TotalSpace.mk' F (u ![1, t]) (Ψ ![1, t] v) =
            TotalSpace.mk' F (u ![0, t]) (Ψ ![0, t] v)) ∧
          ∀ s v, TotalSpace.mk' F (u ![s, 1]) (Ψ ![s, 1] v) =
            TotalSpace.mk' F (u ![s, 0]) (Ψ ![s, 0] v) :=
  ⟨exists_continuous_frame_of_torusClutchingNumber_eq_zero hF hR hT,
    fun ⟨_, hΨc, hΨR, hΨT⟩ ↦ torusClutchingNumber_eq_zero_of_frame hΨc hΨR hΨT⟩

omit [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℂ F E]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℂ (E x)] in
/-- **Sections along the square that agree on opposite edges descend to the torus.** Let `u` be a
quotient map from the square onto `X` that identifies only points whose coordinates differ by
integers, such as the torus glued from the square along opposite edges. A section `ψ` of `E`
along `u`, continuous on the square and taking the same values on opposite edges, is `s ∘ u` for a
continuous section `s` of `E` over `X`. -/
theorem exists_continuous_section_apply_eq {u : C(Fin 2 → I, X)} (hu : Topology.IsQuotientMap u)
    (hfib : ∀ y y', u y = u y' → ∀ i, ∃ n : ℤ, (y' i : ℝ) - y i = n) {ψ : ∀ y, E (u y)}
    (hψ : Continuous fun y ↦ TotalSpace.mk' F (u y) (ψ y))
    (hR : ∀ t,
      TotalSpace.mk' F (u ![1, t]) (ψ ![1, t]) = TotalSpace.mk' F (u ![0, t]) (ψ ![0, t]))
    (hT : ∀ s,
      TotalSpace.mk' F (u ![s, 1]) (ψ ![s, 1]) = TotalSpace.mk' F (u ![s, 0]) (ψ ![s, 0])) :
    ∃ s : Π x, E x, (Continuous fun x ↦ TotalSpace.mk' F x (s x)) ∧ ∀ y, s (u y) = ψ y := by
  -- The section, as a map of the square to the total space.
  set g : (Fin 2 → I) → TotalSpace F E := fun y ↦ TotalSpace.mk' F (u y) (ψ y)
  -- It is constant on the fibres of `u`, which glue only opposite edges.
  have hgR (s s' t : I) (hs : ∃ n : ℤ, (s' : ℝ) - s = n) : g ![s, t] = g ![s', t] := by
    obtain ⟨n, hn⟩ := hs
    rcases unitInterval.eq_or_of_sub_eq_intCast hn with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (hR t).symm
    · exact hR t
  have hgT (s t t' : I) (ht : ∃ n : ℤ, (t' : ℝ) - t = n) : g ![s, t] = g ![s, t'] := by
    obtain ⟨n, hn⟩ := ht
    rcases unitInterval.eq_or_of_sub_eq_intCast hn with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (hT s).symm
    · exact hT s
  have hgu (y y' : Fin 2 → I) (h : u y = u y') : g y = g y' := by
    have hy := hfib y y' h
    have hη (z : Fin 2 → I) : z = ![z 0, z 1] := by ext i; fin_cases i <;> rfl
    rw [hη y, hη y', hgR _ _ _ (hy 0), hgT _ _ _ (hy 1)]
  -- So it descends to a continuous section over `X`, read at a chosen preimage of each point.
  have hsurj := hu.surjective
  set s : Π x, E x := fun x ↦
    cast (congrArg E (Function.surjInv_eq hsurj x)) (ψ (Function.surjInv hsurj x))
  have hsg (x : X) : TotalSpace.mk' F x (s x) = g (Function.surjInv hsurj x) :=
    TotalSpace.mk_cast (Function.surjInv_eq hsurj x) _
  refine ⟨s, ?_, fun y ↦ ?_⟩
  · rw [funext hsg, hu.continuous_iff]
    exact hψ.congr fun y ↦ (hgu _ _ (Function.surjInv_eq hsurj (u y))).symm
  · exact TotalSpace.mk_inj.1 ((hsg (u y)).trans (hgu _ _ (Function.surjInv_eq hsurj (u y))))

/-- **Lines over a torus with clutching number zero have a nowhere vanishing section.** Let `E` be
a complex line bundle over `X`, `dim_ℂ F = 1`, and let `u` be a quotient map from the square onto
`X` that identifies exactly the points whose coordinates differ by integers, so that `X` is the
torus glued from the square along opposite edges. If the torus clutching number of `E` along `u` is
`0`, then `E` has a continuous nowhere vanishing section over `X`. -/
theorem exists_continuous_forall_ne_zero_of_torusClutchingNumber_eq_zero (hF : finrank ℂ F = 1)
    {u : C(Fin 2 → I, X)} (hu : Topology.IsQuotientMap u)
    (hfib : ∀ y y', u y = u y' ↔ ∀ i, ∃ n : ℤ, (y' i : ℝ) - y i = n)
    (h₀ : torusClutchingNumber F E u = 0) :
    ∃ s : Π x, E x, (Continuous fun x ↦ TotalSpace.mk' F x (s x)) ∧ ∀ x, s x ≠ 0 := by
  have hR (t : I) : u ![1, t] = u ![0, t] := (hfib _ _).2 fun i ↦ by
    fin_cases i
    · exact ⟨-1, by simp⟩
    · exact ⟨0, by simp⟩
  have hT (s : I) : u ![s, 1] = u ![s, 0] := (hfib _ _).2 fun i ↦ by
    fin_cases i
    · exact ⟨0, by simp⟩
    · exact ⟨-1, by simp⟩
  obtain ⟨Ψ, hΨc, hΨR, hΨT⟩ := exists_continuous_frame_of_torusClutchingNumber_eq_zero hF hR hT h₀
  have : Nontrivial F := Module.nontrivial_of_finrank_eq_succ hF
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  -- The frame applied to `v` descends to a section over `X`.
  obtain ⟨s, hs, hsu⟩ := exists_continuous_section_apply_eq hu (fun y y' ↦ (hfib y y').1)
    (ψ := fun y ↦ Ψ y v)
    (hΨc.comp (continuous_id.prodMk continuous_const)) (fun t ↦ hΨR t v) fun s ↦ hΨT s v
  refine ⟨s, hs, fun x hx ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hu.surjective x
  rw [hsu] at hx
  exact hv ((Ψ y).map_eq_zero_iff.1 hx)

/-- **A nowhere vanishing section forces clutching number zero.** If a complex line bundle `E`,
`dim_ℂ F = 1`, has a continuous nowhere vanishing section over `X`, then its torus clutching number
along every map `u` of the square is `0`. -/
theorem torusClutchingNumber_eq_zero_of_continuous_ne_zero (hF : finrank ℂ F = 1)
    (u : C(Fin 2 → I, X)) {s : Π x, E x} (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x))
    (hs₀ : ∀ x, s x ≠ 0) : torusClutchingNumber F E u = 0 := by
  by_cases hper : (∀ t, u ![1, t] = u ![0, t]) ∧ ∀ s, u ![s, 1] = u ![s, 0]
  swap
  · exact torusClutchingNumber_eq_zero_of_not_periodic hper
  obtain ⟨hR, hT⟩ := hper
  -- The frame `w ↦ φ w • s (u y)` of the pulled-back line, for an isomorphism `φ : F ≃ ℂ`.
  let φ : F ≃L[ℂ] ℂ := ContinuousLinearEquiv.ofFinrankEq (by rw [hF, Module.finrank_self])
  let Ψ : ∀ y, F ≃L[ℂ] E (u y) := fun y ↦ φ.trans (VectorBundle.lineCoord hF (hs₀ (u y))).symm
  have hΨ (y : Fin 2 → I) (w : F) :
      TotalSpace.mk' F (u y) (Ψ y w) = TotalSpace.mk' F (u y) (φ w • s (u y)) := by
    simp [Ψ, VectorBundle.lineCoord_symm_apply]
  refine torusClutchingNumber_eq_zero_of_frame (Ψ := Ψ) ?_ (fun t w ↦ ?_) fun s' w ↦ ?_
  · simp only [hΨ]
    exact (φ.continuous.comp continuous_snd).smul_totalSpace
      (hs.comp ((map_continuous u).comp continuous_fst))
  · rw [hΨ, hΨ, hR t]
  · rw [hΨ, hΨ, hT s']

/-- **Torus clutching numbers of lines over a torus.** Let `E` be a complex line bundle over `X`,
`dim_ℂ F = 1`, and `u` a quotient map from the square onto `X` that identifies exactly the points
whose coordinates differ by integers. The torus clutching number of `E` along `u` is `0` exactly
when `E` has a continuous nowhere vanishing section over `X`. -/
theorem torusClutchingNumber_eq_zero_iff_exists_continuous_forall_ne_zero (hF : finrank ℂ F = 1)
    {u : C(Fin 2 → I, X)} (hu : Topology.IsQuotientMap u)
    (hfib : ∀ y y', u y = u y' ↔ ∀ i, ∃ n : ℤ, (y' i : ℝ) - y i = n) :
    torusClutchingNumber F E u = 0 ↔
      ∃ s : Π x, E x, (Continuous fun x ↦ TotalSpace.mk' F x (s x)) ∧ ∀ x, s x ≠ 0 :=
  ⟨exists_continuous_forall_ne_zero_of_torusClutchingNumber_eq_zero hF hu hfib,
    fun ⟨_, hs, hs₀⟩ ↦ torusClutchingNumber_eq_zero_of_continuous_ne_zero hF u hs hs₀⟩

end TauCeti
