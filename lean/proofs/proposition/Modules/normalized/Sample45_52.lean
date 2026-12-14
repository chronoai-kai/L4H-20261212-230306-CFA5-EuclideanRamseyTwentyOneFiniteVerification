import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 864658080 (.node 199536480 (.node 145495350 (.leaf 0) (.leaf 169303680)) (.node 465585120 (.leaf 349188840) (.leaf 756575820))) (.node 1312103520 (.node 1163962800 (.leaf 931170240) (.leaf 1296987120)) (.node 1513151640 (.leaf 1396755360) (.leaf 1529779680))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2735312580 (.node 2124232110 (.node 2095133040 (.leaf 1862340480) (.leaf 2116296000)) (.node 2394437760 (.leaf 2327925600) (.leaf 2627230320))) (.node 3142699560 (.node 2920488480 (.leaf 2793510720) (.leaf 3059559360)) (.node 3491888400 (.leaf 3259095840) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1568286720 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 45 52 25540669440) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3957473520 (.node 3688866720 (.node 3617238240 (.leaf 3581424000) (.leaf 3653052480)) (.node 3760495200 (.leaf 3724680960) (.leaf 3796309440))) (.node 4190266080 (.node 4102968870 (.leaf 4073869800) (.leaf 4162878720)) (.node 4528873440 (.leaf 4306662360) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5121436320 (.node 4822131600 (.node 4655851200 (.leaf 4601076480) (.leaf 4714049340)) (.node 5039274240 (.leaf 4925400480) (.leaf 5054924160))) (.node 5919582240 (.node 5470625160 (.leaf 5354228880) (.leaf 5587021440)) (.node 6052606560 (.leaf 5936210280) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4589339040 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 45 52 25540669440) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3545609760 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 45 52 25540669440) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7081794720 (.node 6692786100 (.node 6518191680 (.leaf 6475865760) (.leaf 6584703840)) (.node 6983776800 (.leaf 6750984240) (.leaf 7017032880))) (.node 7280058240 (.node 7216569360 (.leaf 7100173080) (.leaf 7249825440)) (.node 7914947040 (.leaf 7449361920) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 8779605120 (.node 8347276080 (.node 8147739600 (.leaf 8114483520) (.leaf 8264135880)) (.node 8613324720 (.leaf 8380532160) (.leaf 8671522860))) (.node 9282603330 (.node 8888443200 (.leaf 8846117280) (.leaf 9078909840)) (.node 9428098680 (.leaf 9311702400) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8084250720 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 45 52 25540669440) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 10325034720 (.node 9893683800 (.node 9777287520 (.leaf 9692635680) (.leaf 9886836960)) (.node 10109848320 (.leaf 10010080080) (.leaf 10242872640))) (.node 10708457760 (.node 10542177360 (.leaf 10438908480) (.leaf 10650259620)) (.node 10774969920 (.leaf 10763232480) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 11675442240 (.node 11261340090 (.node 11174042880 (.leaf 11057646600) (.leaf 11201430240)) (.node 11603813760 (.leaf 11406835440) (.leaf 11639628000))) (.node 11818699200 (.node 11747070720 (.leaf 11711256480) (.leaf 11782884960)) (.node 11872420560 (.leaf 11854513440) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 10835435520 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 45 52 25540669440) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 9444726720 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 45 52 25540669440) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6285399120 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 45 52 25540669440) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 13248012960 (.node 12628996380 (.node 12570798240 (.leaf 12443820480) (.leaf 12595302720)) (.node 13036383360 (.leaf 12969871200) (.leaf 13240076850))) (.node 13851157320 (.node 13501968480 (.leaf 13269175920) (.leaf 13834529280)) (.node 14052205440 (.leaf 13967553600) (.leaf 14067321840))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 15131516400 (.node 14607733140 (.node 14499650880 (.leaf 14433138720) (.leaf 14549535000)) (.node 14898723840 (.leaf 14665931280) (.leaf 15015120120))) (.node 15829894080 (.node 15218813610 (.leaf 15164772480) (.leaf 15364308960)) (.node 15999197760 (.leaf 15952416480) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 14200346160 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 45 52 25540669440) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 16803390240 (.node 16495015680 (.node 16295479200 (.leaf 16262223120) (.leaf 16487190720)) (.node 16586469900 (.leaf 16528271760) (.leaf 16761064320))) (.node 17226649440 (.node 16993856880 (.leaf 16925388480) (.leaf 17197550370)) (.node 17363586240 (.leaf 17359673760) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 18565206660 (.node 18024795360 (.node 17692234560 (.leaf 17607582720) (.leaf 17808630840)) (.node 18157819680 (.leaf 18108810720) (.leaf 18411775200))) (.node 18972593640 (.node 18689916960 (.leaf 18623404800) (.leaf 18856197360)) (.node 19215967680 (.leaf 19088989920) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 17592466320 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 45 52 25540669440) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 16048992960 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 45 52 25540669440) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 40209624000 (.node 19769460480 (.node 19697832000 (.leaf 19662017760) (.leaf 19733646240)) (.node 40040320320 (.leaf 19787367600) (.leaf 40162842720))) (.node 40705441920 (.node 40505905440 (.leaf 40472649360) (.leaf 40697616960)) (.node 40796896140 (.leaf 40738698000) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 41818008960 (.node 41407976610 (.node 41135814720 (.leaf 41013816480) (.leaf 41204283120)) (.node 41570100000 (.leaf 41437075680) (.leaf 41574012480))) (.node 42135453360 (.node 42012210240 (.leaf 41902660800) (.leaf 42019057080)) (.node 42368245920 (.leaf 42235221600) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 40971490560 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 45 52 25540669440) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 43519956480 (.node 43066623600 (.node 42833831040 (.leaf 42775632900) (.leaf 42900343200)) (.node 43299416160 (.leaf 43183019880) (.leaf 43386713370))) (.node 43908258240 (.node 43836629760 (.leaf 43765001280) (.leaf 43872444000)) (.node 43979886720 (.leaf 43944072480) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 44754369660 (.node 44230586400 (.node 44051515200 (.leaf 44015700960) (.leaf 44087329440)) (.node 44569193760 (.leaf 44430122880) (.leaf 44696171520))) (.node 45394549200 (.node 45161756640 (.leaf 45095244480) (.leaf 45373386240)) (.node 45676350720 (.leaf 45627341760) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 43997793840 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 45 52 25540669440) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 42622201440 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 45 52 25540669440) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 19554575040 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 45 52 25540669440) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 12304749600 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 45 52 25540669440) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 46859772960 (.node 46192695120 (.node 46092926880 (.leaf 45976530600) (.leaf 46177578720)) (.node 46558512000 (.leaf 46425487680) (.leaf 46791304560))) (.node 47256889680 (.node 47024097120 (.leaf 46981771200) (.leaf 47198691540)) (.node 47297970720 (.leaf 47290145760) (.leaf 47489682240))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 48653645040 (.node 48174366240 (.node 47785963680 (.leaf 47736168480) (.leaf 47955267360)) (.node 48566347830 (.leaf 48420852480) (.leaf 48620388960))) (.node 49033464480 (.node 48886437600 (.leaf 48770041320) (.leaf 48928763520)) (.node 49177428300 (.leaf 49119230160) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 47522938320 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 45 52 25540669440) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 50283192960 (.node 49732956000 (.node 49584815280 (.leaf 49485047040) (.leaf 49717839600)) (.node 49934004120 (.leaf 49817607840) (.leaf 49950632160))) (.node 50748778080 (.node 50537148480 (.leaf 50515985520) (.leaf 50545084590)) (.node 51156165060 (.leaf 50815290240) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 51966462240 (.node 51679948320 (.node 51341340960 (.leaf 51214363200) (.leaf 51480411840)) (.node 51912740880 (.leaf 51894833760) (.leaf 51930648000))) (.node 52109719200 (.node 52038090720 (.leaf 52002276480) (.leaf 52073904960)) (.node 52523821350 (.leaf 52145533440) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 51189858720 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 45 52 25540669440) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 49352022720 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 45 52 25540669440) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 53542288800 (.node 53076703680 (.node 53010191520 (.leaf 52727514840) (.leaf 53021928960)) (.node 53242984080 (.leaf 53134901820) (.leaf 53460126720))) (.node 53898324480 (.node 53775081360 (.leaf 53675313120) (.leaf 53891477640)) (.node 54092525760 (.leaf 54007873920) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 55005556320 (.node 54546972480 (.node 54473459040 (.leaf 54340434720) (.leaf 54502558110)) (.node 54896718240 (.leaf 54706251600) (.leaf 54939044160))) (.node 55437885360 (.node 55171836720 (.leaf 55113638580) (.leaf 55404629280)) (.node 55637421840 (.leaf 55521025560) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 54336522240 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 45 52 25540669440) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 56684988360 (.node 56452195800 (.node 55870214400 (.leaf 55700910720) (.leaf 56335799520)) (.node 56505103200 (.leaf 56481294870) (.leaf 56535336000))) (.node 57092375340 (.node 56801384640 (.leaf 56703366720) (.leaf 57034177200)) (.node 57266969760 (.leaf 57200457600) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 58452095520 (.node 57865579200 (.node 57732554880 (.leaf 57499762320) (.leaf 57848951160)) (.node 58314536280 (.leaf 58198140000) (.leaf 58430932560))) (.node 59071112100 (.node 58730237280 (.leaf 58663725120) (.leaf 58963029840)) (.node 59184084960 (.leaf 59129310240) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 57309295680 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 45 52 25540669440) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 55670677920 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 45 52 25540669440) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 52611118560 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 45 52 25540669440) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 60024666240 (.node 59622282720 (.node 59478499080 (.leaf 59395358880) (.leaf 59594895360)) (.node 59953037760 (.leaf 59827687920) (.leaf 59988852000))) (.node 60167923200 (.node 60096294720 (.leaf 60060480480) (.leaf 60132108960)) (.node 60293273040 (.leaf 60203737440) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 61390723680 (.node 60864672960 (.node 60642461880 (.leaf 60526065600) (.leaf 60725602080)) (.node 61049848860 (.leaf 60991650720) (.leaf 61157931120))) (.node 61690028400 (.node 61660929330 (.leaf 61457235840) (.leaf 61668865440)) (.node 61922820960 (.leaf 61806424680) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 60498678240 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 45 52 25540669440) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 63028585620 (.node 62488174320 (.node 62272009800 (.leaf 62255381760) (.leaf 62388406080)) (.node 62853991200 (.leaf 62621198640) (.leaf 62920503360))) (.node 63615857760 (.node 63435972600 (.leaf 63319576320) (.leaf 63585624960)) (.node 63785161440 (.leaf 63639666090) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 65181916800 (.node 64716331680 (.node 64450283040 (.leaf 64420050240) (.leaf 64683075600)) (.node 64949124240 (.leaf 64915868160) (.leaf 65007322380))) (.node 65573988480 (.node 65346240960 (.leaf 65224242720) (.leaf 65414709360)) (.node 65647501920 (.leaf 65618402850) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 64250746560 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 45 52 25540669440) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 62216874720 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 45 52 25540669440) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 66660834240 (.node 66229483320 (.node 66028435200 (.leaf 65784438720) (.leaf 66222636480)) (.node 66445647840 (.leaf 66345879600) (.leaf 66578672160))) (.node 66986059140 (.node 66877976880 (.leaf 66832627680) (.leaf 66927861000)) (.node 67110769440 (.leaf 67044257280) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 68082870240 (.node 67730382720 (.node 67509842400 (.leaf 67393446120) (.leaf 67597139610)) (.node 68011241760 (.leaf 67975427520) (.leaf 68047056000))) (.node 68208220080 (.node 68154498720 (.leaf 68118684480) (.leaf 68190312960)) (.node 68261941440 (.leaf 68226127200) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 67277049840 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 45 52 25540669440) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 69583812480 (.node 68964795900 (.node 68779620000 (.leaf 68640549120) (.leaf 68906597760)) (.node 69372182880 (.leaf 69305670720) (.leaf 69575876370))) (.node 70186956840 (.node 69837768000 (.leaf 69604975440) (.leaf 69970792320)) (.node 70388004960 (.leaf 70303353120) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 71350919640 (.node 71001730800 (.node 70768938240 (.leaf 70635913920) (.leaf 70943532660)) (.node 71192197440 (.leaf 71087496480) (.leaf 71234523360))) (.node 71700108480 (.node 71500572000 (.leaf 71467315920) (.leaf 71508396960)) (.node 72165693600 (.leaf 71946594720) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 45 52 25540669440) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 70403121360 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 45 52 25540669440) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 68441012640 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 45 52 25540669440) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 65780526240 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 45 52 25540669440) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 59256288000 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 45 52 25540669440) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 45760366080 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 45 52 25540669440) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (45 * maximumGapScale : ℕ) 21
      (52 * (maximumGapScale / 10) : ℕ) 1529779680 =
      [0, 731633760, 3990729600, 9710775360, 15364308960, 19288526400, 19355038560, 24676011360, 29464886880, 31127690880, 31260715200, 37313321760, 50881802400, 51081338880, 53276240160, 53276240160, 78816909600, 81809956800, 89791416000, 91121659200, 95977046880] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 45 52 1529779680 = 25540669440 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 45 52 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 45 52 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 45 52 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 45 52 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 45 52 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 45 52 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 45 52 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 45 52 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 45 52 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 45 52 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 45 52 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 45 52 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 45 52 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 45 52 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 45 52 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 45 52 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 45 52 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 45 52 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 45 52 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 45 52 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 45 52 20 phases = true := by
  decide +kernel

theorem exactSample_45_52 :
    ramseyMaxGap ((45 : ℕ) : ℝ) 21 (((52 : ℕ) : ℝ)/10) =
      ((25540669440 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 45 52 (by decide) 25540669440 1529779680 phases ?_ phasesBound witnessGap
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
