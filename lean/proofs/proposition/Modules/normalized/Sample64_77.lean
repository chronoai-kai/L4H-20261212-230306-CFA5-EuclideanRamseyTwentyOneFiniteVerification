import NatCertificate

private theorem witnessPoints :
    intSortedPoints (64 * maximumGapScale : ℕ) 21
      (77 * (maximumGapScale / 10) : ℕ) 6119118720 =
      [0, 7981459200, 19853879760, 27136961280, 41636612160, 46724792400, 62920503360, 65048892480, 79182726480, 80878786560, 83140200000, 117227682000, 117227682000, 118291876560, 121750508880, 124943092560, 125707982400, 131860357200, 135684806400, 144730460160, 147557226960] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 64 77 6119118720 = 34087482000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 64 77 0 34087482000 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 64 77 1 34087482000 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 64 77 2 34087482000 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 64 77 3 34087482000 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 64 77 4 34087482000 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 64 77 5 34087482000 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 64 77 6 34087482000 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 64 77 7 34087482000 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 64 77 8 34087482000 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 64 77 9 34087482000 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 64 77 10 34087482000 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 64 77 11 34087482000 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 64 77 12 34087482000 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 64 77 13 34087482000 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 64 77 14 34087482000 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 64 77 15 34087482000 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 64 77 16 34087482000 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 64 77 17 34087482000 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 64 77 18 34087482000 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 64 77 19 34087482000 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 64 77 20 34087482000 = true := by
  decide +kernel

theorem exactSample_64_77 :
    ramseyMaxGap ((64 : ℕ) : ℝ) 21 (((77 : ℕ) : ℝ)/10) =
      ((34087482000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 64 77 (by decide) 34087482000 6119118720 ?_ witnessGap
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
