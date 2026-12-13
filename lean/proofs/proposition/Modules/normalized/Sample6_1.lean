import NatCertificate

private theorem witnessPoints :
    intSortedPoints (6 * maximumGapScale : ℕ) 21
      (1 * (maximumGapScale / 10) : ℕ) 465585120 =
      [0, 0, 0, 2793510720, 2793510720, 2793510720, 3724680960, 4888643760, 4888643760, 5819814000, 8380532160, 8613324720, 8613324720, 9311702400, 9311702400, 10475665200, 10475665200, 10475665200, 12105213120, 13269175920, 13269175920] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 6 1 465585120 = 2793510720 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 6 1 0 2793510720 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 6 1 1 2793510720 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 6 1 2 2793510720 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 6 1 3 2793510720 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 6 1 4 2793510720 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 6 1 5 2793510720 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 6 1 6 2793510720 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 6 1 7 2793510720 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 6 1 8 2793510720 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 6 1 9 2793510720 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 6 1 10 2793510720 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 6 1 11 2793510720 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 6 1 12 2793510720 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 6 1 13 2793510720 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 6 1 14 2793510720 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 6 1 15 2793510720 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 6 1 16 2793510720 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 6 1 17 2793510720 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 6 1 18 2793510720 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 6 1 19 2793510720 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 6 1 20 2793510720 = true := by
  decide +kernel

theorem exactSample_6_1 :
    ramseyMaxGap ((6 : ℕ) : ℝ) 21 (((1 : ℕ) : ℝ)/10) =
      ((2793510720 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 6 1 (by decide) 2793510720 465585120 ?_ witnessGap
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
