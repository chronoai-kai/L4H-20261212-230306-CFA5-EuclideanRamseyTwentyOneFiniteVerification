import NatCertificate

private theorem witnessPoints :
    intSortedPoints (54 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 81244603440 =
      [0, 0, 5121436320, 16761064320, 20951330400, 26072766720, 30263032800, 33522128640, 40505905440, 42833831040, 42833831040, 47489682240, 48886437600, 51214363200, 51679948320, 55870214400, 82408566240, 82408566240, 105687822240, 111740428800, 118724205600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 54 7 81244603440 = 26538351840 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 54 7 0 26538351840 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 54 7 1 26538351840 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 54 7 2 26538351840 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 54 7 3 26538351840 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 54 7 4 26538351840 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 54 7 5 26538351840 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 54 7 6 26538351840 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 54 7 7 26538351840 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 54 7 8 26538351840 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 54 7 9 26538351840 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 54 7 10 26538351840 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 54 7 11 26538351840 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 54 7 12 26538351840 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 54 7 13 26538351840 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 54 7 14 26538351840 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 54 7 15 26538351840 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 54 7 16 26538351840 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 54 7 17 26538351840 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 54 7 18 26538351840 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 54 7 19 26538351840 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 54 7 20 26538351840 = true := by
  decide +kernel

theorem exactSample_54_7 :
    ramseyMaxGap ((54 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((26538351840 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 54 7 (by decide) 26538351840 81244603440 ?_ witnessGap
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
