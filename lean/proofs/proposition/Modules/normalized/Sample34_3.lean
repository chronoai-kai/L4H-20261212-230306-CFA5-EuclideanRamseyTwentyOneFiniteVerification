import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 543182640 (.node 199536480 (.node 129329200 (.node 116396280 (.leaf 77597520) .empty) (.leaf 133024320)) (.node 304421040 (.leaf 232792560) (.leaf 465585120))) (.node 831402000 (.node 698377680 (.leaf 620780160) (.leaf 805820400)) (.node 931170240 (.leaf 872972100) (.leaf 964426320))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1629547920 (.node 1513151640 (.node 1163962800 (.leaf 1121636880) (.leaf 1333266480)) (.node 1529779680 (.leaf 1526084560) (.leaf 1596291840))) (.node 1997115120 (.node 1862340480 (.leaf 1701176400) (.leaf 1939938000)) (.node 2095133040 (.leaf 2017535520) (.leaf 2202575760))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1112231120 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 34 3 15131516400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2793510720 (.node 2518392240 (.node 2361181680 (.node 2269727460 (.leaf 2228157360) .empty) (.leaf 2508986480)) (.node 2638315680 (.leaf 2560718160) (.leaf 2730021840))) (.node 3026303280 (.node 2922839920 (.leaf 2909907000) (.leaf 2993047200)) (.node 3259095840 (.leaf 3097931760) (.leaf 3336693360))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 3915147600 (.node 3624912720 (.node 3599331120 (.leaf 3414290880) (.leaf 3621217600)) (.node 3666482820 (.leaf 3647083440) (.leaf 3757937040))) (.node 4190266080 (.node 4035071040 (.leaf 3957473520) (.leaf 4126777200)) (.node 4319595280 (.leaf 4306662360) (.leaf 4389802560))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3393870480 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 34 3 15131516400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2224462240 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 34 3 15131516400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 5154692400 (.node 4996086480 (.node 4733448720 (.node 4655851200 (.leaf 4456314720) .empty) (.leaf 4811046240)) (.node 5021668080 (.leaf 5017972960) (.leaf 5043838800))) (.node 5497485840 (.node 5354228880 (.leaf 5311902960) (.leaf 5431826400)) (.node 5587021440 (.leaf 5523532560) (.leaf 5716350640))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 6418423440 (.node 6130204080 (.node 5853070080 (.leaf 5819814000) (.leaf 6052606560)) (.node 6207801600 (.leaf 6162876720) (.leaf 6392841840))) (.node 6708658320 (.node 6551447760 (.leaf 6440594160) (.leaf 6621655040)) (.node 6828581760 (.leaf 6750984240) (.leaf 6894241200))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 5786557920 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 34 3 15131516400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 7526959440 (.node 7216569360 (.node 7113106000 (.leaf 6983776800) (.leaf 7183313280)) (.node 7332965640 (.leaf 7249825440) (.leaf 7449361920))) (.node 7837349520 (.node 7604556960 (.leaf 7559632080) (.leaf 7789597200)) (.node 7973145180 (.leaf 7948203120) (.leaf 8018410400))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 8646580800 (.node 8380532160 (.node 8290996560 (.leaf 8225337120) (.leaf 8317043280)) (.node 8528672880 (.leaf 8509861360) (.leaf 8613324720))) (.node 9001312320 (.node 8846117280 (.leaf 8729721000) (.leaf 8923714800)) (.node 9234104880 (.leaf 9186352560) (.leaf 9344958480))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 8147739600 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 34 3 15131516400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 6920287920 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 34 3 15131516400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 4423058640 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 34 3 15131516400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 10010080080 (.node 9713798640 (.node 9622092480 (.node 9544494960 (.leaf 9415165760) .empty) (.leaf 9687751920)) (.node 9906616720 (.leaf 9777287520) (.leaf 9925428240))) (.node 10320470160 (.node 10109848320 (.leaf 10043336160) (.leaf 10126476360)) (.node 10630860240 (.leaf 10328638320) (.leaf 10708457760))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 11303372080 (.node 11018847840 (.node 10874738160 (.leaf 10766655900) (.leaf 10941250320)) (.node 11110554000 (.leaf 11084507280) (.leaf 11174042880))) (.node 11506603680 (.node 11406835440 (.leaf 11322183600) (.leaf 11440091520)) (.node 11585906640 (.leaf 11523231720) (.leaf 11717225520))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 10741713840 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 34 3 15131516400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 12481262640 (.node 12163411260 (.node 12105213120 (.leaf 11872420560) (.leaf 12138469200)) (.node 12338005680 (.leaf 12271493520) (.leaf 12415603200))) (.node 12803590800 (.node 12570798240 (.leaf 12507309360) (.leaf 12718938960)) (.node 12903359040 (.leaf 12836846880) (.leaf 12919987080))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 13560166620 (.node 13424370960 (.node 13113980880 (.leaf 13036383360) (.leaf 13269175920)) (.node 13527834320 (.leaf 13501968480) (.leaf 13535224560))) (.node 13878018000 (.node 13734761040 (.leaf 13668248880) (.leaf 13812358560)) (.node 13967553600 (.leaf 13904064720) (.leaf 14115694320))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 12982662000 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 34 3 15131516400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 11725393680 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 34 3 15131516400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 14898723840 (.node 14494399920 (.node 14379417360 (.node 14316742440 (.leaf 14300114400) .empty) (.leaf 14433138720)) (.node 14665931280 (.leaf 14510736240) (.leaf 14821126320))) (.node 15209113920 (.node 14931979920 (.leaf 14924589680) (.leaf 15065004240)) (.node 15364308960 (.leaf 15274773360) (.leaf 15416040640))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 15891155280 (.node 15724079280 (.node 15696869760 (.leaf 15597101520) (.leaf 15713497800)) (.node 15776172720 (.leaf 15763381920) (.leaf 15829894080))) (.node 16295479200 (.node 16062686640 (.leaf 15907491600) (.leaf 16217881680)) (.node 16328735280 (.leaf 16321345040) (.leaf 16461759600))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 15512449680 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 34 3 15131516400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 17120834640 (.node 16909205040 (.node 16761064320 (.leaf 16605869280) (.leaf 16812796000)) (.node 17093625120 (.leaf 16993856880) (.leaf 17110253160))) (.node 17304246960 (.node 17172928080 (.leaf 17160137280) (.leaf 17226649440)) (.node 17674327440 (.leaf 17614637040) (.leaf 17692234560))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 18390612240 (.node 17925027120 (.node 17858514960 (.leaf 17725490640) (.leaf 17866828980)) (.node 18209551360 (.leaf 18002624640) (.leaf 18305960400))) (.node 18556892640 (.node 18507008520 (.leaf 18490380480) (.leaf 18517590000)) (.node 18623404800 (.leaf 18569683440) (.leaf 18660161520))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 17718100400 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 34 3 15131516400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 16528271760 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 34 3 15131516400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 14200346160 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 34 3 15131516400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 9369900540 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 34 3 15131516400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 19476977520 (.node 19255270320 (.node 19088989920 (.node 19071082800 (.leaf 19011392400) .empty) (.leaf 19114855760)) (.node 19321782480 (.leaf 19263584340) (.leaf 19399380000))) (.node 19903763880 (.node 19787367600 (.leaf 19702715760) (.leaf 19813233440)) (.node 19953648000 (.leaf 19914345360) (.leaf 19966438800))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 20660339700 (.node 20467838160 (.node 20097757680 (.leaf 20056916880) (.leaf 20408147760)) (.node 20511611120 (.leaf 20485745280) (.leaf 20652025680))) (.node 21099471120 (.node 20796135360 (.leaf 20718537840) (.leaf 20873732880)) (.node 21209988800 (.leaf 21184122960) (.leaf 21300519240))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 20020160160 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 34 3 15131516400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 21882500640 (.node 21494513040 (.node 21363194160 (.leaf 21350403360) (.leaf 21416915520)) (.node 21804903120 (.leaf 21649708080) (.leaf 21864593520))) (.node 22181805360 (.node 22048781040 (.leaf 21908366480) (.leaf 22057095060)) (.node 22270488240 (.leaf 22192890720) (.leaf 22322219920))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 22919485680 (.node 22747158720 (.node 22697274600 (.leaf 22606744160) (.leaf 22707856080)) (.node 22825923120 (.leaf 22813670880) (.leaf 22891268400))) (.node 23279256000 (.node 23201658480 (.leaf 23046463440) (.leaf 23261348880)) (.node 23445536400 (.leaf 23305121840) (.leaf 23453850420))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 22580878320 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 34 3 15131516400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 21311100720 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 34 3 15131516400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 24222678480 (.node 24094029960 (.node 23762748240 (.node 23718975280 (.leaf 23667243600) .empty) (.leaf 23977633680)) (.node 24143914080 (.leaf 24104611440) (.leaf 24210426240))) (.node 24598413840 (.node 24316241040 (.leaf 24288023760) (.leaf 24443218800)) (.node 24676011360 (.leaf 24658104240) (.leaf 24701877200))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 25607181600 (.node 25115730640 (.node 24975316080 (.leaf 24842291760) (.leaf 25063998960)) (.node 25374389040 (.leaf 25159503600) (.leaf 25501366800))) (.node 51646692240 (.node 51489481680 (.leaf 51447155760) (.leaf 51498887440)) (.node 51701111280 (.leaf 51679948320) (.leaf 51738146460))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 24753608880 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 34 3 15131516400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 52411582080 (.node 51990338400 (.node 51912740880 (.leaf 51805298160) (.leaf 51986254320)) (.node 52306697520 (.leaf 52145533440) (.leaf 52378326000))) (.node 52533521040 (.node 52481789360 (.leaf 52478094240) (.leaf 52494722280)) (.node 52843911120 (.leaf 52611118560) (.leaf 52886237040))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 53387093760 (.node 53134901820 (.node 53076703680 (.leaf 52999106160) (.leaf 53097866640)) (.node 53309496240 (.leaf 53176471920) (.leaf 53383009680))) (.node 53874849600 (.node 53703452880 (.leaf 53542288800) (.leaf 53775081360)) (.node 53891477640 (.leaf 53878544720) (.leaf 53930276400))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 52895642800 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 34 3 15131516400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 51779716560 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 34 3 15131516400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 23578560720 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 34 3 15131516400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 54706251600 (.node 54395861520 (.node 54282992400 (.node 54240666480 (.leaf 54204852240) .empty) (.leaf 54292398160)) (.node 54494622000 (.leaf 54473459040) (.leaf 54573227280))) (.node 55100208240 (.node 54939044160 (.leaf 54783849120) (.leaf 54990775840)) (.node 55271604960 (.leaf 55171836720) (.leaf 55275300080))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 55792616880 (.node 55601607600 (.node 55338117120 (.leaf 55327031760) (.leaf 55404629280)) (.node 55679747760 (.leaf 55637421840) (.leaf 55689153520))) (.node 56103006960 (.node 55891377360 (.leaf 55870214400) (.leaf 55969982640)) (.node 56180604480 (.leaf 56152015920) (.leaf 56335799520))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 55288233000 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 34 3 15131516400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 56801384640 (.node 56668360320 (.node 56496963600 (.leaf 56413397040) (.leaf 56568592080)) (.node 56723787120 (.leaf 56684988360) (.leaf 56734872480))) (.node 57085908880 (.node 57034177200 (.leaf 56998362960) (.leaf 57076503120)) (.node 57266969760 (.leaf 57189372240) (.leaf 57288132720))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 57965347440 (.node 57577359840 (.node 57499762320 (.leaf 57441564180) (.leaf 57548771280)) (.node 57810152400 (.leaf 57784286560) (.leaf 57893718960))) (.node 58131627840 (.node 58081743720 (.leaf 58065115680) (.leaf 58120542480)) (.node 58395118320 (.leaf 58198140000) (.leaf 58430932560))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 57366738000 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 34 3 15131516400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 56387531200 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 34 3 15131516400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 59387968640 (.node 58838319540 (.node 58684888080 (.node 58663725120 (.leaf 58586127600) .empty) (.leaf 58763493360)) (.node 58974115200 (.leaf 58896517680) (.leaf 59206907760))) (.node 59791873680 (.node 59528383200 (.leaf 59478499080) (.leaf 59594895360)) (.node 59879419600 (.leaf 59827687920) (.leaf 59982882960))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 60784724000 (.node 60293273040 (.node 60160248720 (.leaf 60081643440) (.leaf 60235074900)) (.node 60370870560 (.leaf 60317777520) (.leaf 60603663120))) (.node 61188629040 (.node 60925138560 (.leaf 60875254440) (.leaf 60991650720)) (.node 61276174960 (.leaf 61224443280) (.leaf 61379638320))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 60060480480 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 34 3 15131516400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 62181479360 (.node 61690028400 (.node 61557004080 (.leaf 61478398800) (.leaf 61631830260)) (.node 61767625920 (.leaf 61714532880) (.leaf 62000418480))) (.node 62585384400 (.node 62321893920 (.leaf 62272009800) (.leaf 62388406080)) (.node 62672930320 (.leaf 62621198640) (.leaf 62776393680))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 63785161440 (.node 63086783760 (.node 62953759440 (.leaf 62875154160) (.leaf 63028585620)) (.node 63668765160 (.leaf 63397173840) (.leaf 63718649280))) (.node 64250746560 (.node 64069685680 (.leaf 63982139760) (.leaf 64173149040)) (.node 64483539120 (.leaf 64271909520) (.leaf 65181916800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 34 3 15131516400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 62853991200 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 34 3 15131516400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 61457235840 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 34 3 15131516400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 58482664240 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 34 3 15131516400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 54007873920 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 34 3 15131516400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 18701002320 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 34 3 15131516400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (34 * maximumGapScale : ℕ) 21
      (3 * (maximumGapScale / 10) : ℕ) 20020160160 =
      [0, 698377680, 698377680, 11872420560, 11872420560, 12803590800, 13036383360, 17459442000, 17459442000, 32590958400, 32590958400, 36315639360, 40738698000, 46558512000, 46558512000, 54939044160, 54939044160, 57732554880, 58430932560, 63086783760, 67044257280] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 34 3 20020160160 = 15131516400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 34 3 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 34 3 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 34 3 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 34 3 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 34 3 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 34 3 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 34 3 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 34 3 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 34 3 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 34 3 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 34 3 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 34 3 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 34 3 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 34 3 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 34 3 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 34 3 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 34 3 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 34 3 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 34 3 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 34 3 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 34 3 20 phases = true := by
  decide +kernel

theorem exactSample_34_3 :
    ramseyMaxGap ((34 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((15131516400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 34 3 (by decide) 15131516400 20020160160 phases ?_ phasesBound witnessGap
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
