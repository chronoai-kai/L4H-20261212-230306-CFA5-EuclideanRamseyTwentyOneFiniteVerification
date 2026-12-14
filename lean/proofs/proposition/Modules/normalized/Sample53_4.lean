import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 973496160 (.node 523783260 (.node 413853440 (.node 356035680 (.leaf 77597520) .empty) (.leaf 465585120)) (.node 785674890 (.leaf 620780160) (.leaf 864658080))) (.node 1396755360 (.node 1163962800 (.node 1047566520 (.leaf 1015822080) .empty) (.leaf 1289312640)) (.node 1788827040 (.leaf 1603682080) (.leaf 1795828320))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2878162560 (.node 2386123740 (.node 2276193920 (.node 2228157360 (.leaf 2218376160) .empty) (.leaf 2327925600)) (.node 2648015370 (.leaf 2483120640) (.leaf 2726998560))) (.node 3259095840 (.node 3026303280 (.leaf 2909907000) (.leaf 3151653120)) (.node 3466022560 (.leaf 3330724320) (.leaf 3658168800))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1939938000 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 53 4 30263032800) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4740503040 (.node 4248464220 (.node 4138534400 (.node 4090497840 (.leaf 4080716640) .empty) (.leaf 4190266080)) (.node 4522826880 (.leaf 4510355850) (.leaf 4589339040))) (.node 5193064800 (.node 5013993600 (.leaf 4772247480) (.leaf 5121436320)) (.node 5520509280 (.leaf 5328363040) (.leaf 5664618960))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6634587960 (.node 6372696330 (.node 6052606560 (.node 6000874880 (.leaf 5952838320) .empty) (.leaf 6110804700)) (.node 6420173760 (.leaf 6385167360) (.leaf 6602843520))) (.node 6932045120 (.node 6673386720 (.leaf 6645169440) (.leaf 6876334080)) (.node 7055405280 (.leaf 6983776800) (.leaf 7382849760))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5943057120 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 53 4 30263032800) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3802278480 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 53 4 30263032800) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8465184000 (.node 7973145180 (.node 7863215360 (.node 7815178800 (.leaf 7613686080) .empty) (.leaf 7914947040)) (.node 8247507840 (.leaf 8235036810) (.leaf 8282514240))) (.node 8846117280 (.node 8535727200 (.node 8507509920 (.leaf 8496928440) .empty) (.leaf 8794385600)) (.node 9078909840 (.leaf 8917745760) (.leaf 9245190240))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10359268920 (.node 9725555840 (.node 9622092480 (.node 9476026560 (.leaf 9466897440) .empty) (.leaf 9677519280)) (.node 10109848320 (.leaf 9777287520) (.leaf 10327524480))) (.node 10708457760 (.node 10398067680 (.leaf 10369850400) (.leaf 10656726080)) (.node 10941250320 (.leaf 10780086240) (.leaf 11041018560))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9389299920 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 53 4 30263032800) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 12189864960 (.node 11539859760 (.node 11338367040 (.node 11329237920 (.leaf 11251640400) .empty) (.leaf 11484432960)) (.node 11639628000 (.leaf 11587896320) (.leaf 11972188800))) (.node 12570798240 (.node 12232190880 (.leaf 12221609400) (.leaf 12260408160)) (.node 12803590800 (.leaf 12642426720) (.leaf 12821497920))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 13786492720 (.node 13346773440 (.node 13191578400 (.node 13113980880 (.leaf 12913860960) .empty) (.leaf 13200707520)) (.node 13450236800 (.leaf 13402200240) (.leaf 13501968480))) (.node 14122748640 (.node 14083949880 (.leaf 13834529280) (.leaf 14094531360)) (.node 14504767200 (.leaf 14433138720) (.leaf 14665931280))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 12903359040 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 53 4 30263032800) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 11107530720 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 53 4 30263032800) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7526959440 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 53 4 30263032800) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 15648833200 (.node 15053918880 (.node 14871336480 (.node 14776201440 (.leaf 14765699520) .empty) (.leaf 14976321360)) (.node 15312577280 (.leaf 15209113920) (.leaf 15364308960))) (.node 16208181990 (.node 15956871840 (.node 15946290360 (.leaf 15696869760) .empty) (.leaf 15985089120)) (.node 16367107680 (.leaf 16295479200) (.leaf 16470073620))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 17559210240 (.node 16916259360 (.node 16733676960 (.node 16628040000 (.leaf 16546178880) .empty) (.leaf 16761064320)) (.node 17174917760 (.leaf 17071454400) (.leaf 17511173680))) (.node 17861538240 (.node 17819212320 (.leaf 17808630840) (.leaf 17847429600)) (.node 18157819680 (.leaf 18070522470) (.leaf 18332414100))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 16528271760 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 53 4 30263032800) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 19421550720 (.node 18778599840 (.node 18596017440 (.node 18490380480 (.leaf 18408519360) .empty) (.leaf 18623404800)) (.node 19037258240 (.leaf 18933794880) (.leaf 19407548160))) (.node 19723878720 (.node 19681552800 (.leaf 19670971320) (.leaf 19709770080)) (.node 19932862950 (.leaf 19853879760) (.leaf 20020160160))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 21416915520 (.node 20485745280 (.node 20352720960 (.node 20270859840 (.leaf 20252952720) .empty) (.leaf 20458357920)) (.node 21269888640 (.leaf 20640940320) (.leaf 21283891200))) (.node 21586219200 (.node 21543893280 (.leaf 21533311800) (.leaf 21572110560)) (.node 21795203430 (.leaf 21716220240) (.leaf 22057095060))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 20194754580 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 53 4 30263032800) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 18390612240 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 53 4 30263032800) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 23279256000 (.node 22312271520 (.node 22148549280 (.node 22133200320 (.leaf 22128986880) .empty) (.leaf 22215061440)) (.node 22503280800 (.leaf 22348085760) (.leaf 23146231680))) (.node 23448559680 (.node 23406233760 (.leaf 23395652280) (.leaf 23434451040)) (.node 23657543910 (.leaf 23578560720) (.leaf 23919435540))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 25141596480 (.node 24210426240 (.node 24010889760 (.node 23995540800 (.leaf 23991327360) .empty) (.leaf 24174612000)) (.node 24559615080 (.leaf 24365621280) (.leaf 25008572160))) (.node 25335590280 (.node 25296791520 (.leaf 25257992760) (.leaf 25310900160)) (.node 25781776020 (.leaf 25440901200) (.leaf 25839974160))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 23977633680 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 53 4 30263032800) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 26870912640 (.node 26036952480 (.node 25901235360 (.node 25873230240 (.leaf 25857881280) .empty) (.leaf 25969303360)) (.node 26227961760 (.leaf 26072766720) (.leaf 26305559280))) (.node 27173240640 (.node 27120333240 (.leaf 27003936960) (.leaf 27159132000)) (.node 27303241680 (.leaf 27197930760) (.leaf 27495387920))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 28167899760 (.node 27831643840 (.node 27735570720 (.node 27716008320 (.leaf 27702314640) .empty) (.leaf 27763575840)) (.node 27935107200 (.leaf 27899292960) (.leaf 28090302240))) (.node 29021472480 (.node 28733253120 (.leaf 28666740960) (.leaf 28866277440)) (.node 29060271240 (.leaf 29035581120) (.leaf 29077907040))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 27644116500 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 53 4 30263032800) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 25853667840 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 53 4 30263032800) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 22115293200 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 53 4 30263032800) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 14683838400 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 53 4 30263032800) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 30030240240 (.node 29693984320 (.node 29506456980 (.node 29386637280 (.leaf 29357728400) .empty) (.leaf 29597911200)) (.node 29797447680 (.leaf 29761633440) (.leaf 29952642720))) (.node 30922611720 (.node 30883812960 (.node 30728617920 (.leaf 30529081440) .empty) (.leaf 30897921600)) (.node 31027922640 (.leaf 30940247520) (.leaf 31220068880))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 31892580720 (.node 31630689090 (.node 31556324800 (.node 31460251680 (.leaf 31368797460) .empty) (.leaf 31623973920)) (.node 31803045120 (.leaf 31659788160) (.leaf 31814983200))) (.node 32746153440 (.node 32394922560 (.leaf 32391421920) (.leaf 32590958400)) (.node 32784952200 (.leaf 32760262080) (.leaf 32802588000))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 31248977760 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 53 4 30263032800) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 33754921200 (.node 33493029570 (.node 33418665280 (.node 33322592160 (.leaf 33231137940) .empty) (.leaf 33486314400)) (.node 33665385600 (.leaf 33522128640) (.leaf 33677323680))) (.node 34349835520 (.node 34257263040 (.leaf 34253762400) (.leaf 34298103840)) (.node 34608493920 (.leaf 34453298880) (.leaf 34622602560))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 35527726080 (.node 35281005760 (.node 35093478420 (.node 34973658720 (.leaf 34664928480) .empty) (.leaf 35184932640)) (.node 35355370050 (.leaf 35348654880) (.leaf 35384469120))) (.node 36160444320 (.node 35617261680 (.leaf 35539664160) (.leaf 36116102880)) (.node 36315639360 (.leaf 36212176000) (.leaf 36470834400))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 34647292680 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 53 4 30263032800) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 33111318240 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 53 4 30263032800) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 37390066560 (.node 37047273120 (.node 36897620760 (.node 36644287680 (.leaf 36527268960) .empty) (.leaf 36955818900)) (.node 37217710530 (.leaf 37143346240) (.leaf 37246809600))) (.node 38177979840 (.node 38022784800 (.node 37978443360 (.leaf 37479602160) .empty) (.leaf 38074516480)) (.node 38371973640 (.leaf 38333174880) (.leaf 38389609440))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 39678198560 (.node 39080051010 (.node 38909613600 (.node 38888609760 (.leaf 38818159380) .empty) (.leaf 39005686720)) (.node 39252407040 (.leaf 39109150080) (.leaf 39341942640))) (.node 40040320320 (.node 39840783840 (.leaf 39774271680) (.leaf 39885125280)) (.node 40251949920 (.leaf 40234314120) (.leaf 40294275840))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 38506628160 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 53 4 30263032800) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 41540539040 (.node 41114747520 (.node 40868027200 (.node 40771954080 (.leaf 40750950240) .empty) (.leaf 40971490560)) (.node 41293818720 (.leaf 41204283120) (.leaf 41437075680))) (.node 42156616320 (.node 41747465760 (.leaf 41636612160) (.leaf 42114290400)) (.node 42523440960 (.leaf 42231309120) (.leaf 42634294560))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 86706275040 (.node 86206760640 (.node 43066623600 (.node 42977088000 (.leaf 42833831040) .empty) (.leaf 86199759360)) (.node 86391905600 (.leaf 86249643480) (.leaf 86598832320))) (.node 87022091520 (.node 86948021160 (.leaf 86831624880) (.leaf 86979765600)) (.node 87064417440 (.leaf 87025618680) (.leaf 87130929600))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 42730367680 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 53 4 30263032800) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 40368968640 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 53 4 30263032800) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 36509633160 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 53 4 30263032800) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 88461172800 (.node 87917990160 (.node 87530002560 (.node 87471804420 (.leaf 87447840480) .empty) (.leaf 87581734240)) (.node 88062099840 (.leaf 87995587680) (.leaf 88254246080))) (.node 88842106080 (.node 88747686720 (.node 88693965360 (.leaf 88568615520) .empty) (.leaf 88810361640)) (.node 88887959160 (.leaf 88884432000) (.leaf 88926757920))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 90116586560 (.node 89392343040 (.node 89310180960 (.node 89237148000 (.leaf 89185416320) .empty) (.leaf 89334144900)) (.node 89857928160 (.leaf 89780330640) (.leaf 89924440320))) (.node 90556305840 (.node 90356769360 (.leaf 90323513280) (.leaf 90430956000)) (.node 90704446560 (.leaf 90610027200) (.leaf 90746772480))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 88993270080 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 53 4 30263032800) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 91720268640 (.node 91099488480 (.node 90855610560 (.node 90838107360 (.leaf 90789098400) .empty) (.leaf 91047756800)) (.node 91196485380 (.leaf 91172521440) (.leaf 91642671120))) (.node 92185853760 (.node 91875463680 (.leaf 91786780800) (.leaf 91978927040)) (.node 92293296480 (.leaf 92219109840) (.leaf 92418646320))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 93058825860 (.node 92717951040 (.node 92651438880 (.node 92612640120 (.leaf 92609112960) .empty) (.leaf 92700447840)) (.node 92961828960 (.leaf 92910097280) (.leaf 93034861920))) (.node 93649121280 (.node 93505011600 (.leaf 93320717490) (.leaf 93582609120)) (.node 93841267520 (.leaf 93737804160) (.leaf 94048194240))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 92472367680 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 53 4 30263032800) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 90750299640 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 53 4 30263032800) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 95367352080 (.node 94513779360 (.node 94471453440 (.node 94334708160 (.leaf 94280986800) .empty) (.leaf 94474980600)) (.node 94921166340 (.leaf 94705490880) (.leaf 95183057970))) (.node 95703608000 (.node 95511461760 (.leaf 95444949600) (.leaf 95600144640)) (.node 96039863920 (.leaf 95943790800) (.leaf 96143327280))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 97331794560 (.node 96783506820 (.node 96376119840 (.node 96337321080 (.leaf 96333793920) .empty) (.leaf 96567831360)) (.node 97229692560 (.leaf 97045398450) (.leaf 97307290080))) (.node 97806131280 (.node 97462485120 (.leaf 97373802240) (.leaf 97565948480)) (.node 98005667760 (.leaf 97902204400) (.leaf 98059389120))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 96197048640 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 53 4 30263032800) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 99236142720 (.node 98645847300 (.node 98430171840 (.node 98238460320 (.leaf 98199661560) .empty) (.leaf 98587649160)) (.node 99169630560 (.leaf 98907738930) (.leaf 99194135040))) (.node 99764544880 (.node 99428288960 (.leaf 99324825600) (.leaf 99668471760)) (.node 99921729600 (.leaf 99868008240) (.leaf 100058474880))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 101730348720 (.node 101031971040 (.node 100508187780 (.node 100292512320 (.leaf 100100800800) .empty) (.leaf 100770079410)) (.node 101290629440 (.leaf 101187166080) (.leaf 101530812240))) (.node 101963141280 (.node 101920815360 (.leaf 101784070080) (.leaf 101924342520)) (.node 103825481760 (.leaf 102894311520) (.leaf 104756652000))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 53 4 30263032800) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 100062002040 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 53 4 30263032800) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 98196134400 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 53 4 30263032800) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 94081450320 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 53 4 30263032800) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 87374807520 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 53 4 30263032800) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 29165582160 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 53 4 30263032800) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (53 * maximumGapScale : ℕ) 21
      (4 * (maximumGapScale / 10) : ℕ) 104756652000 =
      [0, 0, 17692234560, 17692234560, 33522128640, 33522128640, 47489682240, 47489682240, 59594895360, 59594895360, 69837768000, 69837768000, 78218300160, 78218300160, 84736491840, 84736491840, 89392343040, 89392343040, 92185853760, 92185853760, 93117024000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 53 4 104756652000 = 30263032800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 53 4 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 53 4 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 53 4 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 53 4 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 53 4 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 53 4 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 53 4 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 53 4 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 53 4 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 53 4 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 53 4 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 53 4 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 53 4 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 53 4 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 53 4 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 53 4 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 53 4 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 53 4 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 53 4 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 53 4 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 53 4 20 phases = true := by
  decide +kernel

theorem exactSample_53_4 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((30263032800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 53 4 (by decide) 30263032800 104756652000 phases ?_ phasesBound witnessGap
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
