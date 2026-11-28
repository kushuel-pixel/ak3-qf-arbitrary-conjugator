import DYDom
import Mathlib.Tactic.FinCases
import DYAt000
import DYAt001
import DYAt002
import DYAt003
import DYAt004
import DYAt005
import DYAt006
import DYAt007
import DYAt008
import DYAt009
import DYAt010
import DYAt011
import DYAt012
import DYAt013
import DYAt014
import DYAt015
import DYAt016
import DYAt017
import DYAt018
import DYAt019
import DYAt020
import DYAt021
import DYAt022
import DYAt023
import DYAt024
import DYAt025
import DYAt026
import DYAt027
import DYAt028
import DYAt029
import DYAt030
import DYAt031
import DYAt032
import DYAt033
import DYAt034
import DYAt035
import DYAt036
import DYAt037
import DYAt038
import DYAt039
import DYAt040
import DYAt041
import DYAt042
import DYAt043
import DYAt044
import DYAt045
import DYAt046
import DYAt047
import DYAt048
import DYAt049
import DYAt050
import DYAt051
import DYAt052
import DYAt053
import DYAt054
import DYAt055
import DYAt056
import DYAt057
import DYAt058
import DYAt059
import DYAt060
import DYAt061
import DYAt062
import DYAt063
import DYAt064
import DYAt065
import DYAt066
import DYAt067
import DYAt068
import DYAt069
import DYAt070
import DYAt071
import DYAt072
import DYAt073
import DYAt074
import DYAt075
import DYAt076
import DYAt077
import DYAt078
import DYAt079
import DYAt080
import DYAt081
import DYAt082
import DYAt083
import DYAt084
import DYAt085
import DYAt086
import DYAt087
import DYAt088
import DYAt089
import DYAt090
import DYAt091
import DYAt092
import DYAt093
import DYAt094
import DYAt095
import DYAt096
import DYAt097
import DYAt098
import DYAt099
import DYAt100
import DYAt101
import DYAt102
import DYAt103
import DYAt104
import DYAt105
import DYAt106
import DYAt107
import DYAt108
import DYAt109
import DYAt110
import DYAt111
import DYAt112
import DYAt113
import DYAt114
import DYAt115
import DYAt116
import DYAt117
import DYAt118
import DYAt119
import DYAt120
import DYAt121
import DYAt122
import DYAt123
import DYAt124
import DYAt125
import DYAt126
import DYAt127
import DYAt128
import DYAt129
import DYAt130
import DYAt131
import DYAt132
import DYAt133
import DYAt134
import DYAt135
import DYAt136
import DYAt137
import DYAt138
import DYAt139
import DYAt140
import DYAt141
import DYAt142
import DYAt143
import DYAt144
import DYAt145
import DYAt146
import DYAt147
import DYAt148
import DYAt149
import DYAt150
import DYAt151
import DYAt152
import DYAt153
import DYAt154
import DYAt155
import DYAt156
import DYAt157
import DYAt158
import DYAt159
import DYAt160
import DYAt161
import DYAt162
import DYAt163
import DYAt164
import DYAt165
import DYAt166
import DYAt167
import DYAt168
import DYAt169
import DYAt170
import DYAt171
import DYAt172
import DYAt173
import DYAt174
import DYAt175
import DYAt176
import DYAt177
import DYAt178
import DYAt179
import DYAt180
import DYAt181
import DYAt182
import DYAt183
import DYAt184
import DYAt185
import DYAt186
import DYAt187
import DYAt188
import DYAt189
import DYAt190
import DYAt191
import DYAt192
import DYAt193
import DYAt194
import DYAt195
import DYAt196
import DYAt197
import DYAt198
import DYAt199
import DYAt200
import DYAt201
import DYAt202
import DYAt203
import DYAt204
import DYAt205
import DYAt206
import DYAt207
import DYAt208
import DYAt209
import DYAt210
import DYAt211
import DYAt212
import DYAt213
import DYAt214
import DYAt215
import DYAt216
import DYAt217
namespace AK3.KernelTrial.BatchDY
open AK3.SSeven.QfLongCurvatureWalks AK3.SSeven.QfLongAnnularCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem checked34 {k : ℕ} (lo : 3 ≤ k) (hi : k ≤ 4) {a : Fin 218} {w : ℤ}
    (walk : Walk (graph true false) k a a 0 w) :
    w ≤ ((k : ℤ) - 2) * scale true := by
  fin_cases a
  · exact Seed0.checked_original_walk all_edge_domination lo hi walk
  · exact Seed1.checked_original_walk all_edge_domination lo hi walk
  · exact Seed2.checked_original_walk all_edge_domination lo hi walk
  · exact Seed3.checked_original_walk all_edge_domination lo hi walk
  · exact Seed4.checked_original_walk all_edge_domination lo hi walk
  · exact Seed5.checked_original_walk all_edge_domination lo hi walk
  · exact Seed6.checked_original_walk all_edge_domination lo hi walk
  · exact Seed7.checked_original_walk all_edge_domination lo hi walk
  · exact Seed8.checked_original_walk all_edge_domination lo hi walk
  · exact Seed9.checked_original_walk all_edge_domination lo hi walk
  · exact Seed10.checked_original_walk all_edge_domination lo hi walk
  · exact Seed11.checked_original_walk all_edge_domination lo hi walk
  · exact Seed12.checked_original_walk all_edge_domination lo hi walk
  · exact Seed13.checked_original_walk all_edge_domination lo hi walk
  · exact Seed14.checked_original_walk all_edge_domination lo hi walk
  · exact Seed15.checked_original_walk all_edge_domination lo hi walk
  · exact Seed16.checked_original_walk all_edge_domination lo hi walk
  · exact Seed17.checked_original_walk all_edge_domination lo hi walk
  · exact Seed18.checked_original_walk all_edge_domination lo hi walk
  · exact Seed19.checked_original_walk all_edge_domination lo hi walk
  · exact Seed20.checked_original_walk all_edge_domination lo hi walk
  · exact Seed21.checked_original_walk all_edge_domination lo hi walk
  · exact Seed22.checked_original_walk all_edge_domination lo hi walk
  · exact Seed23.checked_original_walk all_edge_domination lo hi walk
  · exact Seed24.checked_original_walk all_edge_domination lo hi walk
  · exact Seed25.checked_original_walk all_edge_domination lo hi walk
  · exact Seed26.checked_original_walk all_edge_domination lo hi walk
  · exact Seed27.checked_original_walk all_edge_domination lo hi walk
  · exact Seed28.checked_original_walk all_edge_domination lo hi walk
  · exact Seed29.checked_original_walk all_edge_domination lo hi walk
  · exact Seed30.checked_original_walk all_edge_domination lo hi walk
  · exact Seed31.checked_original_walk all_edge_domination lo hi walk
  · exact Seed32.checked_original_walk all_edge_domination lo hi walk
  · exact Seed33.checked_original_walk all_edge_domination lo hi walk
  · exact Seed34.checked_original_walk all_edge_domination lo hi walk
  · exact Seed35.checked_original_walk all_edge_domination lo hi walk
  · exact Seed36.checked_original_walk all_edge_domination lo hi walk
  · exact Seed37.checked_original_walk all_edge_domination lo hi walk
  · exact Seed38.checked_original_walk all_edge_domination lo hi walk
  · exact Seed39.checked_original_walk all_edge_domination lo hi walk
  · exact Seed40.checked_original_walk all_edge_domination lo hi walk
  · exact Seed41.checked_original_walk all_edge_domination lo hi walk
  · exact Seed42.checked_original_walk all_edge_domination lo hi walk
  · exact Seed43.checked_original_walk all_edge_domination lo hi walk
  · exact Seed44.checked_original_walk all_edge_domination lo hi walk
  · exact Seed45.checked_original_walk all_edge_domination lo hi walk
  · exact Seed46.checked_original_walk all_edge_domination lo hi walk
  · exact Seed47.checked_original_walk all_edge_domination lo hi walk
  · exact Seed48.checked_original_walk all_edge_domination lo hi walk
  · exact Seed49.checked_original_walk all_edge_domination lo hi walk
  · exact Seed50.checked_original_walk all_edge_domination lo hi walk
  · exact Seed51.checked_original_walk all_edge_domination lo hi walk
  · exact Seed52.checked_original_walk all_edge_domination lo hi walk
  · exact Seed53.checked_original_walk all_edge_domination lo hi walk
  · exact Seed54.checked_original_walk all_edge_domination lo hi walk
  · exact Seed55.checked_original_walk all_edge_domination lo hi walk
  · exact Seed56.checked_original_walk all_edge_domination lo hi walk
  · exact Seed57.checked_original_walk all_edge_domination lo hi walk
  · exact Seed58.checked_original_walk all_edge_domination lo hi walk
  · exact Seed59.checked_original_walk all_edge_domination lo hi walk
  · exact Seed60.checked_original_walk all_edge_domination lo hi walk
  · exact Seed61.checked_original_walk all_edge_domination lo hi walk
  · exact Seed62.checked_original_walk all_edge_domination lo hi walk
  · exact Seed63.checked_original_walk all_edge_domination lo hi walk
  · exact Seed64.checked_original_walk all_edge_domination lo hi walk
  · exact Seed65.checked_original_walk all_edge_domination lo hi walk
  · exact Seed66.checked_original_walk all_edge_domination lo hi walk
  · exact Seed67.checked_original_walk all_edge_domination lo hi walk
  · exact Seed68.checked_original_walk all_edge_domination lo hi walk
  · exact Seed69.checked_original_walk all_edge_domination lo hi walk
  · exact Seed70.checked_original_walk all_edge_domination lo hi walk
  · exact Seed71.checked_original_walk all_edge_domination lo hi walk
  · exact Seed72.checked_original_walk all_edge_domination lo hi walk
  · exact Seed73.checked_original_walk all_edge_domination lo hi walk
  · exact Seed74.checked_original_walk all_edge_domination lo hi walk
  · exact Seed75.checked_original_walk all_edge_domination lo hi walk
  · exact Seed76.checked_original_walk all_edge_domination lo hi walk
  · exact Seed77.checked_original_walk all_edge_domination lo hi walk
  · exact Seed78.checked_original_walk all_edge_domination lo hi walk
  · exact Seed79.checked_original_walk all_edge_domination lo hi walk
  · exact Seed80.checked_original_walk all_edge_domination lo hi walk
  · exact Seed81.checked_original_walk all_edge_domination lo hi walk
  · exact Seed82.checked_original_walk all_edge_domination lo hi walk
  · exact Seed83.checked_original_walk all_edge_domination lo hi walk
  · exact Seed84.checked_original_walk all_edge_domination lo hi walk
  · exact Seed85.checked_original_walk all_edge_domination lo hi walk
  · exact Seed86.checked_original_walk all_edge_domination lo hi walk
  · exact Seed87.checked_original_walk all_edge_domination lo hi walk
  · exact Seed88.checked_original_walk all_edge_domination lo hi walk
  · exact Seed89.checked_original_walk all_edge_domination lo hi walk
  · exact Seed90.checked_original_walk all_edge_domination lo hi walk
  · exact Seed91.checked_original_walk all_edge_domination lo hi walk
  · exact Seed92.checked_original_walk all_edge_domination lo hi walk
  · exact Seed93.checked_original_walk all_edge_domination lo hi walk
  · exact Seed94.checked_original_walk all_edge_domination lo hi walk
  · exact Seed95.checked_original_walk all_edge_domination lo hi walk
  · exact Seed96.checked_original_walk all_edge_domination lo hi walk
  · exact Seed97.checked_original_walk all_edge_domination lo hi walk
  · exact Seed98.checked_original_walk all_edge_domination lo hi walk
  · exact Seed99.checked_original_walk all_edge_domination lo hi walk
  · exact Seed100.checked_original_walk all_edge_domination lo hi walk
  · exact Seed101.checked_original_walk all_edge_domination lo hi walk
  · exact Seed102.checked_original_walk all_edge_domination lo hi walk
  · exact Seed103.checked_original_walk all_edge_domination lo hi walk
  · exact Seed104.checked_original_walk all_edge_domination lo hi walk
  · exact Seed105.checked_original_walk all_edge_domination lo hi walk
  · exact Seed106.checked_original_walk all_edge_domination lo hi walk
  · exact Seed107.checked_original_walk all_edge_domination lo hi walk
  · exact Seed108.checked_original_walk all_edge_domination lo hi walk
  · exact Seed109.checked_original_walk all_edge_domination lo hi walk
  · exact Seed110.checked_original_walk all_edge_domination lo hi walk
  · exact Seed111.checked_original_walk all_edge_domination lo hi walk
  · exact Seed112.checked_original_walk all_edge_domination lo hi walk
  · exact Seed113.checked_original_walk all_edge_domination lo hi walk
  · exact Seed114.checked_original_walk all_edge_domination lo hi walk
  · exact Seed115.checked_original_walk all_edge_domination lo hi walk
  · exact Seed116.checked_original_walk all_edge_domination lo hi walk
  · exact Seed117.checked_original_walk all_edge_domination lo hi walk
  · exact Seed118.checked_original_walk all_edge_domination lo hi walk
  · exact Seed119.checked_original_walk all_edge_domination lo hi walk
  · exact Seed120.checked_original_walk all_edge_domination lo hi walk
  · exact Seed121.checked_original_walk all_edge_domination lo hi walk
  · exact Seed122.checked_original_walk all_edge_domination lo hi walk
  · exact Seed123.checked_original_walk all_edge_domination lo hi walk
  · exact Seed124.checked_original_walk all_edge_domination lo hi walk
  · exact Seed125.checked_original_walk all_edge_domination lo hi walk
  · exact Seed126.checked_original_walk all_edge_domination lo hi walk
  · exact Seed127.checked_original_walk all_edge_domination lo hi walk
  · exact Seed128.checked_original_walk all_edge_domination lo hi walk
  · exact Seed129.checked_original_walk all_edge_domination lo hi walk
  · exact Seed130.checked_original_walk all_edge_domination lo hi walk
  · exact Seed131.checked_original_walk all_edge_domination lo hi walk
  · exact Seed132.checked_original_walk all_edge_domination lo hi walk
  · exact Seed133.checked_original_walk all_edge_domination lo hi walk
  · exact Seed134.checked_original_walk all_edge_domination lo hi walk
  · exact Seed135.checked_original_walk all_edge_domination lo hi walk
  · exact Seed136.checked_original_walk all_edge_domination lo hi walk
  · exact Seed137.checked_original_walk all_edge_domination lo hi walk
  · exact Seed138.checked_original_walk all_edge_domination lo hi walk
  · exact Seed139.checked_original_walk all_edge_domination lo hi walk
  · exact Seed140.checked_original_walk all_edge_domination lo hi walk
  · exact Seed141.checked_original_walk all_edge_domination lo hi walk
  · exact Seed142.checked_original_walk all_edge_domination lo hi walk
  · exact Seed143.checked_original_walk all_edge_domination lo hi walk
  · exact Seed144.checked_original_walk all_edge_domination lo hi walk
  · exact Seed145.checked_original_walk all_edge_domination lo hi walk
  · exact Seed146.checked_original_walk all_edge_domination lo hi walk
  · exact Seed147.checked_original_walk all_edge_domination lo hi walk
  · exact Seed148.checked_original_walk all_edge_domination lo hi walk
  · exact Seed149.checked_original_walk all_edge_domination lo hi walk
  · exact Seed150.checked_original_walk all_edge_domination lo hi walk
  · exact Seed151.checked_original_walk all_edge_domination lo hi walk
  · exact Seed152.checked_original_walk all_edge_domination lo hi walk
  · exact Seed153.checked_original_walk all_edge_domination lo hi walk
  · exact Seed154.checked_original_walk all_edge_domination lo hi walk
  · exact Seed155.checked_original_walk all_edge_domination lo hi walk
  · exact Seed156.checked_original_walk all_edge_domination lo hi walk
  · exact Seed157.checked_original_walk all_edge_domination lo hi walk
  · exact Seed158.checked_original_walk all_edge_domination lo hi walk
  · exact Seed159.checked_original_walk all_edge_domination lo hi walk
  · exact Seed160.checked_original_walk all_edge_domination lo hi walk
  · exact Seed161.checked_original_walk all_edge_domination lo hi walk
  · exact Seed162.checked_original_walk all_edge_domination lo hi walk
  · exact Seed163.checked_original_walk all_edge_domination lo hi walk
  · exact Seed164.checked_original_walk all_edge_domination lo hi walk
  · exact Seed165.checked_original_walk all_edge_domination lo hi walk
  · exact Seed166.checked_original_walk all_edge_domination lo hi walk
  · exact Seed167.checked_original_walk all_edge_domination lo hi walk
  · exact Seed168.checked_original_walk all_edge_domination lo hi walk
  · exact Seed169.checked_original_walk all_edge_domination lo hi walk
  · exact Seed170.checked_original_walk all_edge_domination lo hi walk
  · exact Seed171.checked_original_walk all_edge_domination lo hi walk
  · exact Seed172.checked_original_walk all_edge_domination lo hi walk
  · exact Seed173.checked_original_walk all_edge_domination lo hi walk
  · exact Seed174.checked_original_walk all_edge_domination lo hi walk
  · exact Seed175.checked_original_walk all_edge_domination lo hi walk
  · exact Seed176.checked_original_walk all_edge_domination lo hi walk
  · exact Seed177.checked_original_walk all_edge_domination lo hi walk
  · exact Seed178.checked_original_walk all_edge_domination lo hi walk
  · exact Seed179.checked_original_walk all_edge_domination lo hi walk
  · exact Seed180.checked_original_walk all_edge_domination lo hi walk
  · exact Seed181.checked_original_walk all_edge_domination lo hi walk
  · exact Seed182.checked_original_walk all_edge_domination lo hi walk
  · exact Seed183.checked_original_walk all_edge_domination lo hi walk
  · exact Seed184.checked_original_walk all_edge_domination lo hi walk
  · exact Seed185.checked_original_walk all_edge_domination lo hi walk
  · exact Seed186.checked_original_walk all_edge_domination lo hi walk
  · exact Seed187.checked_original_walk all_edge_domination lo hi walk
  · exact Seed188.checked_original_walk all_edge_domination lo hi walk
  · exact Seed189.checked_original_walk all_edge_domination lo hi walk
  · exact Seed190.checked_original_walk all_edge_domination lo hi walk
  · exact Seed191.checked_original_walk all_edge_domination lo hi walk
  · exact Seed192.checked_original_walk all_edge_domination lo hi walk
  · exact Seed193.checked_original_walk all_edge_domination lo hi walk
  · exact Seed194.checked_original_walk all_edge_domination lo hi walk
  · exact Seed195.checked_original_walk all_edge_domination lo hi walk
  · exact Seed196.checked_original_walk all_edge_domination lo hi walk
  · exact Seed197.checked_original_walk all_edge_domination lo hi walk
  · exact Seed198.checked_original_walk all_edge_domination lo hi walk
  · exact Seed199.checked_original_walk all_edge_domination lo hi walk
  · exact Seed200.checked_original_walk all_edge_domination lo hi walk
  · exact Seed201.checked_original_walk all_edge_domination lo hi walk
  · exact Seed202.checked_original_walk all_edge_domination lo hi walk
  · exact Seed203.checked_original_walk all_edge_domination lo hi walk
  · exact Seed204.checked_original_walk all_edge_domination lo hi walk
  · exact Seed205.checked_original_walk all_edge_domination lo hi walk
  · exact Seed206.checked_original_walk all_edge_domination lo hi walk
  · exact Seed207.checked_original_walk all_edge_domination lo hi walk
  · exact Seed208.checked_original_walk all_edge_domination lo hi walk
  · exact Seed209.checked_original_walk all_edge_domination lo hi walk
  · exact Seed210.checked_original_walk all_edge_domination lo hi walk
  · exact Seed211.checked_original_walk all_edge_domination lo hi walk
  · exact Seed212.checked_original_walk all_edge_domination lo hi walk
  · exact Seed213.checked_original_walk all_edge_domination lo hi walk
  · exact Seed214.checked_original_walk all_edge_domination lo hi walk
  · exact Seed215.checked_original_walk all_edge_domination lo hi walk
  · exact Seed216.checked_original_walk all_edge_domination lo hi walk
  · exact Seed217.checked_original_walk all_edge_domination lo hi walk
open Lean in
run_cmd do
  for decl in [``checked34, ``all_edge_domination] do
    unless (← collectAxioms decl).all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError m!"Unexpected axiom in {decl}"
#print axioms checked34
end AK3.KernelTrial.BatchDY
