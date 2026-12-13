import NatCertificate

private theorem witnessPoints :
    intSortedPoints (37 * maximumGapScale : ℕ) 21
      (14 * (maximumGapScale / 10) : ℕ) 17692234560 =
      [0, 2327925600, 2327925600, 3724680960, 3724680960, 7449361920, 7449361920, 13967553600, 13967553600, 34918884000, 34918884000, 37712394720, 37712394720, 49352022720, 49352022720, 60991650720, 60991650720, 65181916800, 65181916800, 80546225760, 80546225760] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 37 14 17692234560 = 20951330400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 37 14 0 20951330400 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 37 14 1 20951330400 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 37 14 2 20951330400 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 37 14 3 20951330400 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 37 14 4 20951330400 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 37 14 5 20951330400 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 37 14 6 20951330400 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 37 14 7 20951330400 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 37 14 8 20951330400 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 37 14 9 20951330400 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 37 14 10 20951330400 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 37 14 11 20951330400 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 37 14 12 20951330400 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 37 14 13 20951330400 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 37 14 14 20951330400 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 37 14 15 20951330400 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 37 14 16 20951330400 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 37 14 17 20951330400 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 37 14 18 20951330400 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 37 14 19 20951330400 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 37 14 20 20951330400 = true := by
  decide +kernel

theorem exactSample_37_14 :
    ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((14 : ℕ) : ℝ)/10) =
      ((20951330400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 37 14 (by decide) 20951330400 17692234560 ?_ witnessGap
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
