import TableIntervals

def accepted23 : List (ℕ × ℤ) :=
  [(2,10475665200),
  (3,11290439160),
  (4,10501531040),
  (34,11174042880),
  (81,11174042880),
  (111,10501531040),
  (112,11290439160),
  (113,10475665200)]

def rejected23_0 : List (ℕ × ℤ) :=
  [(0,0),
  (1,48886437600),
  (5,14614199600),
  (6,22813670880),
  (7,20951330400),
  (8,43066623600),
  (9,11639628000),
  (10,28371593250),
  (11,19745041680),
  (12,3259095840),
  (13,2095133040),
  (14,35384469120),
  (15,37246809600),
  (16,5819814000),
  (17,1163962800),
  (18,23279256000),
  (19,698377680),
  (20,9311702400),
  (21,23808330000),
  (22,21184122960)]

def rejected23_1 : List (ℕ × ℤ) :=
  [(23,5354228880),
  (24,4248464220),
  (25,2327925600),
  (26,39574735200),
  (27,6518191680),
  (28,30263032800),
  (29,12338005680),
  (30,20951330400),
  (31,13607783280),
  (32,5375391840),
  (33,14665931280),
  (35,3802278480),
  (36,1396755360),
  (37,31892580720),
  (38,28400692320),
  (39,5819814000),
  (40,18623404800),
  (41,15597101520),
  (42,37797046560),
  (43,13967553600)]

def rejected23_2 : List (ℕ × ℤ) :=
  [(44,36082846800),
  (45,14073368400),
  (46,0),
  (47,6285399120),
  (48,17459442000),
  (49,5354228880),
  (50,8147739600),
  (51,465585120),
  (52,18242471520),
  (53,376049520),
  (54,14665931280),
  (55,1522105200),
  (56,6983776800),
  (57,29099070000),
  (58,51214363200),
  (59,19787367600),
  (60,5013993600),
  (61,8846117280),
  (62,1719083520),
  (63,8528672880)]

def rejected23_3 : List (ℕ × ℤ) :=
  [(64,2560718160),
  (65,18623404800),
  (66,6518191680),
  (67,9311702400),
  (68,20485745280),
  (69,5354228880),
  (70,12697776000),
  (71,44230586400),
  (72,12803590800),
  (73,27321381360),
  (74,11174042880),
  (75,8147739600),
  (76,2793510720),
  (77,34220506320),
  (78,28400692320),
  (79,5354228880),
  (80,6673386720),
  (82,12105213120),
  (83,8867280240),
  (84,7787969280)]

def rejected23_4 : List (ℕ × ℤ) :=
  [(85,5819814000),
  (86,14433138720),
  (87,50050400400),
  (88,4423058640),
  (89,40738698000),
  (90,24443218800),
  (91,17983225260),
  (92,0),
  (93,5587021440),
  (94,2962814400),
  (95,8147739600),
  (96,26072766720),
  (97,3491888400),
  (98,9777287520),
  (99,6052606560),
  (100,43066623600),
  (101,31892580720),
  (102,24676011360),
  (103,17925027120),
  (104,7026102720)]

def rejected23_5 : List (ℕ × ℤ) :=
  [(105,41175184050),
  (106,15131516400),
  (107,37246809600),
  (108,5819814000),
  (109,1163962800),
  (110,7501093600),
  (114,31426995600)]

def rejected23 : List (ℕ × ℤ) := rejected23_0 ++ rejected23_1 ++ rejected23_2 ++ rejected23_3 ++ rejected23_4 ++ rejected23_5

theorem checked_keys_23 : (accepted23.map Prod.fst).toFinset ∪
    (rejected23.map Prod.fst).toFinset = Finset.range (5*23) := by
  decide +kernel

theorem period_card_23 : (tablePeriodIntervals 23 accepted23).card = 8 := by
  decide +kernel

theorem admissible_23 : ∀ entry ∈ accepted23, tableEntryAdmissible 23 entry := by
  intro entry member
  simp only [accepted23, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [tableEntryAdmissible, maximumGapScale]

private theorem rejection_0 : rejectionChecks 23 rejected23_0 = true := by
  decide +kernel

private theorem rejection_1 : rejectionChecks 23 rejected23_1 = true := by
  decide +kernel

private theorem rejection_2 : rejectionChecks 23 rejected23_2 = true := by
  decide +kernel

private theorem rejection_3 : rejectionChecks 23 rejected23_3 = true := by
  decide +kernel

private theorem rejection_4 : rejectionChecks 23 rejected23_4 = true := by
  decide +kernel

private theorem rejection_5 : rejectionChecks 23 rejected23_5 = true := by
  decide +kernel

theorem checked_rejections_23 : ∀ entry ∈ rejected23,
    (((23-1)/4 : ℕ) : ℝ) < ramseyMaxGap ((23 : ℕ) : ℝ) 21 ((entry.1 : ℝ)/10) := by
  apply rejected_of_checks 23 (by decide)
  simp only [rejected23, rejectionChecks_append,
    show (rejectionChecks 23 rejected23_0) = true from rejection_0, show (rejectionChecks 23 rejected23_1) = true from rejection_1, show (rejectionChecks 23 rejected23_2) = true from rejection_2, show (rejectionChecks 23 rejected23_3) = true from rejection_3, show (rejectionChecks 23 rejected23_4) = true from rejection_4, show (rejectionChecks 23 rejected23_5) = true from rejection_5, Bool.and_true]
