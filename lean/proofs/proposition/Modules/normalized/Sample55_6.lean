import NatCertificate

private theorem witnessPoints :
    intSortedPoints (55 * maximumGapScale : ℕ) 21
      (6 * (maximumGapScale / 10) : ℕ) 36082846800 =
      [0, 0, 6052606560, 6052606560, 7216569360, 7216569360, 11639628000, 40738698000, 40738698000, 50283192960, 50283192960, 63086783760, 63086783760, 74260826640, 74260826640, 89392343040, 89392343040, 90556305840, 90556305840, 117327450240, 117327450240] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 55 6 36082846800 = 29099070000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 55 6 0 29099070000 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 55 6 1 29099070000 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 55 6 2 29099070000 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 55 6 3 29099070000 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 55 6 4 29099070000 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 55 6 5 29099070000 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 55 6 6 29099070000 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 55 6 7 29099070000 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 55 6 8 29099070000 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 55 6 9 29099070000 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 55 6 10 29099070000 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 55 6 11 29099070000 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 55 6 12 29099070000 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 55 6 13 29099070000 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 55 6 14 29099070000 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 55 6 15 29099070000 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 55 6 16 29099070000 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 55 6 17 29099070000 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 55 6 18 29099070000 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 55 6 19 29099070000 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 55 6 20 29099070000 = true := by
  decide +kernel

theorem exactSample_55_6 :
    ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ)/10) =
      ((29099070000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 55 6 (by decide) 29099070000 36082846800 ?_ witnessGap
  intro column
  fin_cases column
  · exact cover_0
  · exact cover_1
  · exact cover_2
  · exact cover_3
  · exact cover_4
  · exact cover_5
  · exact cover_6
  · exact cover_7
  · exact cover_8
  · exact cover_9
  · exact cover_10
  · exact cover_11
  · exact cover_12
  · exact cover_13
  · exact cover_14
  · exact cover_15
  · exact cover_16
  · exact cover_17
  · exact cover_18
  · exact cover_19
  · exact cover_20
