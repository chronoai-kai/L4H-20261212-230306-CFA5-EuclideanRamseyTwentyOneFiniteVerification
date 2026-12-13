import CertificateBounds

def intGapsAtMost (period : ℤ) (points : List ℤ) (bound : ℤ) : Bool :=
  decide (period + points.headD 0 - points.getLastD 0 ≤ bound) &&
    (points.zip points.tail).all (fun pair => decide (pair.2 - pair.1 ≤ bound))

private theorem foldMax_atMost (bounds : List ℤ) (initial limit : ℤ) :
    bounds.foldl max initial ≤ limit ↔ initial ≤ limit ∧ ∀ x ∈ bounds, x ≤ limit := by
  induction bounds generalizing initial with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, max_le_iff]
    simp only [List.mem_cons]
    constructor
    · rintro ⟨⟨hi,hx⟩,hxs⟩
      refine ⟨hi, ?_⟩
      rintro y (rfl | hy)
      · exact hx
      · exact hxs y hy
    · rintro ⟨hi,hy⟩
      exact ⟨⟨hi, hy x (Or.inl rfl)⟩, fun y hy' => hy y (Or.inr hy')⟩

private theorem intGapsAtMost_iff (period : ℤ) (xs : List ℤ) (bound : ℤ) (hn : 0 ≤ bound) :
    intGapsAtMost period xs bound = true ↔ intGapOfPoints period xs ≤ bound := by
  unfold intGapsAtMost intGapOfPoints
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, foldMax_atMost]
  simp only [hn, true_and, List.mem_append, List.mem_singleton, List.mem_map,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hwrap,hgap⟩ y (⟨pair,hp,rfl⟩ | rfl)
    · exact hgap pair hp
    · exact hwrap
  · intro h
    exact ⟨h _ (Or.inr rfl), fun pair hp => h _ (Or.inl ⟨pair,hp,rfl⟩)⟩

def fastColumnCheck (p j r : ℕ) (bound : ℤ) : Bool :=
  let period : ℤ := (p * maximumGapScale : ℕ)
  let quadratic : ℤ := (j * (maximumGapScale / 10) : ℕ)
  (scaledCollisionColumn p j r).all (fun beta =>
    intGapsAtMost period (intSortedPoints period 21 quadratic beta) bound)

theorem ramseySampleGap_eq_of_fastChecks (p j : ℕ) (hp : 0 < p) (bound beta : ℤ)
    (hn : 0 ≤ bound) (checks : ∀ r : Fin 21, fastColumnCheck p j r bound = true)
    (attains : scaledGapAt p j beta = bound) :
    ramseyMaxGap (p : ℝ) 21 ((j : ℝ)/10) = (bound : ℝ)/maximumGapScale := by
  apply ramseySampleGap_eq_of_columns p j hp bound beta hn _ attains
  intro r
  have hr := checks r
  rw [fastColumnCheck, List.all_eq_true] at hr
  rw [scaledColumnCheck, List.all_eq_true]
  intro x hx
  exact decide_eq_true ((intGapsAtMost_iff _ _ _ hn).mp (hr x hx))
