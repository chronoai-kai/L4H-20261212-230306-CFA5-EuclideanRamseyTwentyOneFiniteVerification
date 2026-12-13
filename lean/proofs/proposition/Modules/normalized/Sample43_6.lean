import NatCertificate

private theorem witnessPoints :
    intSortedPoints (43 * maximumGapScale : ℕ) 21
      (6 * (maximumGapScale / 10) : ℕ) 13773559800 =
      [0, 232792560, 620780160, 22658475840, 22658475840, 22891268400, 33910116240, 33987713760, 34880085240, 35345670360, 46209323160, 62892789960, 63203180040, 66733867200, 66966659760, 67277049840, 79731451800, 79886646840, 84930485640, 85396070760, 96414918600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 43 6 13773559800 = 22037695680 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 43 6 0 22037695680 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 43 6 1 22037695680 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 43 6 2 22037695680 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 43 6 3 22037695680 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 43 6 4 22037695680 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 43 6 5 22037695680 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 43 6 6 22037695680 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 43 6 7 22037695680 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 43 6 8 22037695680 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 43 6 9 22037695680 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 43 6 10 22037695680 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 43 6 11 22037695680 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 43 6 12 22037695680 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 43 6 13 22037695680 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 43 6 14 22037695680 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 43 6 15 22037695680 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 43 6 16 22037695680 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 43 6 17 22037695680 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 43 6 18 22037695680 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 43 6 19 22037695680 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 43 6 20 22037695680 = true := by
  decide +kernel

theorem exactSample_43_6 :
    ramseyMaxGap ((43 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ)/10) =
      ((22037695680 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 43 6 (by decide) 22037695680 13773559800 ?_ witnessGap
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
