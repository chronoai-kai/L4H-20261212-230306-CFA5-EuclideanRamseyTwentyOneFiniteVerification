import NatCertificate

private theorem witnessPoints :
    intSortedPoints (17 * maximumGapScale : ℕ) 21
      (20 * (maximumGapScale / 10) : ℕ) 0 =
      [0, 0, 2327925600, 2327925600, 4655851200, 4655851200, 9311702400, 9311702400, 18623404800, 18623404800, 20951330400, 20951330400, 20951330400, 30263032800, 30263032800, 34918884000, 34918884000, 34918884000, 37246809600, 37246809600, 37246809600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 17 20 0 = 9311702400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 17 20 0 9311702400 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 17 20 1 9311702400 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 17 20 2 9311702400 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 17 20 3 9311702400 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 17 20 4 9311702400 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 17 20 5 9311702400 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 17 20 6 9311702400 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 17 20 7 9311702400 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 17 20 8 9311702400 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 17 20 9 9311702400 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 17 20 10 9311702400 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 17 20 11 9311702400 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 17 20 12 9311702400 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 17 20 13 9311702400 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 17 20 14 9311702400 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 17 20 15 9311702400 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 17 20 16 9311702400 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 17 20 17 9311702400 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 17 20 18 9311702400 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 17 20 19 9311702400 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 17 20 20 9311702400 = true := by
  decide +kernel

theorem exactSample_17_20 :
    ramseyMaxGap ((17 : ℕ) : ℝ) 21 (((20 : ℕ) : ℝ)/10) =
      ((9311702400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 17 20 (by decide) 9311702400 0 ?_ witnessGap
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
