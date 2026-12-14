-- trureturing-ref: 5c944556f920f3b2806b458e82866ad0544e7b5b
import Target
import D5.S3.Combinatorics.Graph.Domination.TrapezohedralDominationSeries

open D5.S3.Combinatorics.Graph.Domination

private def a381190GraphIso (n : ℕ) :
    a381190Graph n ≃g TrapezohedralMinimalDomination.graph n where
  toFun
    | .alpha => .alpha
    | .beta => .beta
    | .a i => .a i
    | .b i => .b i
  invFun
    | .alpha => .alpha
    | .beta => .beta
    | .a i => .a i
    | .b i => .b i
  left_inv v := by cases v <;> rfl
  right_inv v := by cases v <;> rfl
  map_rel_iff' := by intro u v; cases u <;> cases v <;> rfl

private theorem a381190Dominates_preimage {V W : Type} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (S : Set W) :
    a381190Dominates G (e ⁻¹' S) ↔ a381190Dominates H S := by
  constructor
  · intro h y
    obtain ⟨x, rfl⟩ := e.toEquiv.surjective y
    rcases h x with hx | ⟨w, hw, hadj⟩
    · exact Or.inl hx
    · exact Or.inr ⟨e w, hw, e.map_adj_iff.mpr hadj⟩
  · intro h x
    rcases h (e x) with hx | ⟨w, hw, hadj⟩
    · exact Or.inl hx
    · obtain ⟨v, rfl⟩ := e.toEquiv.surjective w
      exact Or.inr ⟨v, hw, e.map_adj_iff.mp hadj⟩

private theorem a381190Card_admissible {V W : Type} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    Nat.card {S : Set V // a381190Admissible G S} =
      Nat.card {S : Set W // a381190Admissible H S} := by
  let pullback : Set W ≃ Set V :=
    { toFun := fun S => e.toEquiv ⁻¹' S
      invFun := fun T => e.toEquiv.symm ⁻¹' T
      left_inv := e.toEquiv.symm_preimage_preimage
      right_inv := e.toEquiv.preimage_symm_preimage }
  have proper (T S : Set W) : (e ⁻¹' T) ⊂ (e ⁻¹' S) ↔ T ⊂ S := by
    change ((e.toEquiv ⁻¹' T) ⊆ (e.toEquiv ⁻¹' S) ∧
        ¬ (e.toEquiv ⁻¹' S) ⊆ (e.toEquiv ⁻¹' T)) ↔ (T ⊆ S ∧ ¬ S ⊆ T)
    rw [e.toEquiv.preimage_subset, e.toEquiv.preimage_subset]
  have admissible (S : Set W) : a381190Admissible G (pullback S) ↔ a381190Admissible H S := by
    change a381190Admissible G (e ⁻¹' S) ↔ a381190Admissible H S
    have connected := (e.induce (e.toEquiv.bijective.bijOn_preimage (t := S))).connected_iff
    constructor
    · rintro ⟨⟨hDom, hMin⟩, hConn⟩
      refine ⟨⟨(a381190Dominates_preimage e S).mp hDom, ?_⟩, connected.mp hConn⟩
      intro T hProper hSubDom
      exact hMin (e ⁻¹' T) ((proper T S).mpr hProper)
        ((a381190Dominates_preimage e T).mpr hSubDom)
    · rintro ⟨⟨hDom, hMin⟩, hConn⟩
      refine ⟨⟨(a381190Dominates_preimage e S).mpr hDom, ?_⟩, connected.mpr hConn⟩
      intro T hProper hSubDom
      obtain ⟨U, rfl⟩ := pullback.surjective T
      exact hMin U ((proper U S).mp hProper) ((a381190Dominates_preimage e U).mp hSubDom)
  exact Nat.card_congr (pullback.subtypeEquiv (fun S => (admissible S).symm)).symm

private theorem a381190Admissible_iff (n : ℕ)
    (S : Set (TrapezohedralMinimalDomination.Vertex n)) :
    a381190Admissible (TrapezohedralMinimalDomination.graph n) S ↔
      TrapezohedralMinimalDomination.Admissible S := by
  unfold a381190Admissible TrapezohedralMinimalDomination.Admissible
    a381190Dominates SimpleGraph.IsDominating
  rfl

private theorem a381190Count_eq (n : ℕ) :
    a381190Count n = TrapezohedralMinimalDomination.actualCount n := by
  by_cases hn : 3 ≤ n
  · simp only [a381190Count, TrapezohedralMinimalDomination.actualCount, hn, ite_true]
    refine (a381190Card_admissible (a381190GraphIso n)).trans ?_
    exact Nat.card_congr (Equiv.subtypeEquivRight (a381190Admissible_iff n))
  · simp only [a381190Count, TrapezohedralMinimalDomination.actualCount, hn, ite_false]

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, a381190Count_eq, TrapezohedralDominationSeries.actualSeries] using
    TrapezohedralDominationSeries.actual_series
