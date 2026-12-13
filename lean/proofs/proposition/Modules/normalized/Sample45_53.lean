import NatCertificate

private theorem witnessPoints :
    intSortedPoints (45 * maximumGapScale : ℕ) 21
      (53 * (maximumGapScale / 10) : ℕ) 5819814000 =
      [0, 1862340480, 1862340480, 14433138720, 14433138720, 39109150080, 39109150080, 43765001280, 44696171520, 44696171520, 69837768000, 69837768000, 81011810880, 81477396000, 81477396000, 86598832320, 87995587680, 87995587680, 93582609120, 100566385920, 100566385920] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 45 53 5819814000 = 25141596480 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 45 53 0 25141596480 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 45 53 1 25141596480 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 45 53 2 25141596480 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 45 53 3 25141596480 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 45 53 4 25141596480 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 45 53 5 25141596480 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 45 53 6 25141596480 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 45 53 7 25141596480 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 45 53 8 25141596480 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 45 53 9 25141596480 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 45 53 10 25141596480 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 45 53 11 25141596480 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 45 53 12 25141596480 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 45 53 13 25141596480 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 45 53 14 25141596480 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 45 53 15 25141596480 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 45 53 16 25141596480 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 45 53 17 25141596480 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 45 53 18 25141596480 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 45 53 19 25141596480 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 45 53 20 25141596480 = true := by
  decide +kernel

theorem exactSample_45_53 :
    ramseyMaxGap ((45 : ℕ) : ℝ) 21 (((53 : ℕ) : ℝ)/10) =
      ((25141596480 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 45 53 (by decide) 25141596480 5819814000 ?_ witnessGap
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
