#include <iostream>
#include <vector>
#include <fstream>
#include <sstream>
#include <string>
#include <algorithm>
#include <chrono>
#include <map>
#include <random>

std::vector<std::vector<int>> readFile(std::string& fileName, int& numVariables, int& numClauses) {
    std::vector<std::vector<int>> clauses;
    std::ifstream inputFile;
    inputFile.open(fileName);
    if (!inputFile.is_open()) {
        throw std::runtime_error("Cannot open file: " + fileName);
    }
    std::string line;
    while (std::getline(inputFile, line)) {
        if (line.empty())
            continue;
        if(line[0] == 'c')
            continue;

        if (line[0] == 'p'){
            std::istringstream iss(line);
            std::string token;
            iss >> token; // читаем "p"
            iss >> token; // читаем "cnf"
            iss >> numVariables;
            iss >> numClauses;
            continue;
        }

        std::istringstream iss(line);
        std::vector<int> clause;
        int literal;

        while (iss >> literal) {
            if (literal == 0) {
                // Конец клаузы
                if (!clause.empty())
                    clauses.push_back(clause);

                break;
            }
            clause.push_back(literal);
        }
    }
    return  clauses;
}

bool is_satisfied(std::vector<std::vector<int>>& clauses, std::map<int, bool>& assignments) {
    for (int i = 0; i < clauses.size(); i++) {
        bool isSatisfied = false;
        for (int j = 0; j < clauses[i].size(); j++) {
            if (!assignments.contains(abs(clauses[i][j])))
                return false;

            if (clauses[i][j] < 0)
                isSatisfied = isSatisfied || (not assignments[abs(clauses[i][j])]);
            else
                isSatisfied = isSatisfied || assignments[clauses[i][j]];
        }
        if (!isSatisfied)
            return false;
    }
    return true;
}

std::vector<int> findUnitLiterals(std::vector<std::vector<int>>& clauses, std::map<int, bool>& assignments) {
    std::vector<int> unitLiterals;
    for (int i = 0; i < clauses.size(); i++) {
        int unassignedLiteral = 0;
        bool satisfiedLiteral = false;

        for (int literal : clauses[i]) {
            /* Номер переменной */
            int var = abs(literal);
            bool sign = (literal > 0);

            if (assignments.contains(var)) {
                // Переменная назначена
                satisfiedLiteral = satisfiedLiteral || (sign == assignments[var]);
            }
            else {
                // Переменная не назначена
                if (unassignedLiteral == 0) {
                    unassignedLiteral = literal;  // Первый неназначенный литерал
                } else {
                    // Больше одного неназначенного - не единичная переходим к след клаузе
                    unassignedLiteral = 0;
                    break;
                }
            }
        }

        if (!satisfiedLiteral && unassignedLiteral) {
            unitLiterals.push_back(unassignedLiteral);  // Нашли единичную клаузу
        }
    }
    return unitLiterals;
}

/*Обновляем клаузы */
int updClauses(int literal, std::vector<std::vector<int>>& clauses) {
    int var = abs(literal);
    bool sign = (literal > 0);

    for (int i = clauses.size() - 1; i >= 0; i--) {
        bool clauseSatisfied = false;
        for (int j = clauses[i].size() - 1; j >= 0; j--) {
            int currentLiteral = clauses[i][j];
            int currentVar = abs(currentLiteral);

            if (currentVar == var) {
                if (currentLiteral > 0 == sign) {
                    // Литерал выполнен - вся клауза выполнена
                    clauseSatisfied = true;
                    break;
                }
                // Литерал противоречит - удаляем его
                clauses[i].erase(clauses[i].begin() + j);

            }
        }

        if (clauseSatisfied) {
            // Удаляем выполненную клаузу
            clauses.erase(clauses.begin() + i);
        } else if (clauses[i].empty()) {
            // Пустая клауза = конфликт
            return -1;  // CONFLICT
        }
    }
    return 0;
}

int unitPropagate(int literal, std::vector<std::vector<int>>& clauses, std::map<int, bool>& assignments) {
    int var = abs(literal);
    bool sign = (literal > 0);
    /* если sign = false то переменную надо также установить в ложь чтобы клауза стала верной*/
    assignments[abs(literal)] = sign;

    if (updClauses(literal, clauses) != 0)
        return -1;

    return 0;
}

int pureLiteralAssignment(int numVariables, std::vector<std::vector<int>>& clauses,  std::map<int, bool>& assignments) {
    for (int literal = 1; literal <= numVariables; literal++) {
        // Значение переменной уже задано
        if (assignments.contains(literal))
            continue;

        bool isPureT = true;
        bool isPureF = true;

        for (int i = 0; i < clauses.size(); i++) {

            if (std::find(clauses[i].begin(), clauses[i].end(),  -literal) != clauses[i].end()) {
                isPureT = false;
            }
            if (std::find(clauses[i].begin(), clauses[i].end(),  literal) != clauses[i].end()) {
                isPureF = false;
            }
        }

        // Если ни там ни там ни разу не встретилась значит ее уже нет :)
        if (isPureT && isPureF)
            continue;

        if (isPureT) {
            assignments[literal] = true;
            if (updClauses(literal, clauses) != 0)
                return -1;
        }

        else if (isPureF) {
            assignments[literal] = false;
            if (updClauses(-literal, clauses) != 0)
                return -1;
        }

    }
    return 0;
}

int chooseLiteral(int numVariables, std::map<int, bool> assignments) {
    for (int literal = 1; literal <= numVariables; literal++) {
        if (!assignments.contains(literal)) {
            return abs(literal);
        }
    }
    return -1;
}

bool simpleDPLL(int numVariables, std::vector<std::vector<int>> clauses, std::map<int, bool> assignments) {
    /* для каждой дизъюнкты из одной переменной l в Φ: Φ := unit-propagate(l, Φ);*/
    for (int literal : findUnitLiterals(clauses, assignments)) {
        if (unitPropagate(literal, clauses, assignments) != 0)
            return false;
    }

    if (pureLiteralAssignment(numVariables, clauses, assignments) != 0)
        return false;

    if (is_satisfied(clauses, assignments)) {
        return true;
    }

    int l = chooseLiteral(numVariables, assignments);
    if (l == -1)
        return false;

    assignments[l] = true;
    if (simpleDPLL(numVariables, clauses, assignments))
        return true;

    assignments[abs(l)] = false;
    if (simpleDPLL(numVariables, clauses, assignments))
        return true;

    return false;
}

/////////////////////////////////////////////////////////////////////////
///
struct WalkSATState {
std::vector<bool> assignment;              // Текущее присваивание
std::vector<int> clauseSatisfaction;       // Количество true литералов в каждой клаузе
std::vector<bool> isSatisfied;             // Удовлетворена ли клауза
std::vector<std::vector<int>> varToClauses; // Для каждой переменной - список клауз, где она встречается
int satisfiedCount;                        // Количество удовлетворенных клауз
};

int computeClauseSatisfaction(const std::vector<int>& clause,
                             const std::vector<bool>& assignment) {
    int count = 0;
    for (int literal : clause) {
        int var = abs(literal);
        bool sign = (literal > 0);
        if (assignment[var] == sign) {
            count++;
        }
    }
    return count;
}

WalkSATState initState(int numVariables, const std::vector<std::vector<int>>& clauses,
    std::mt19937& gen) {
    WalkSATState state;
    state.assignment.resize(numVariables + 1, false); // индексация с 1
    state.clauseSatisfaction.resize(clauses.size(), 0);
    state.isSatisfied.resize(clauses.size(), false);
    state.varToClauses.resize(numVariables + 1);
    state.satisfiedCount = 0;

    // Заполняем varToClauses
    for (int i = 0; i < clauses.size(); i++) {
        for (int literal : clauses[i]) {
            int var = abs(literal);
            state.varToClauses[var].push_back(i);
        }
    }

    std::uniform_int_distribution<> boolDistrib(0, 1);
    for (int i = 1; i <= numVariables; i++) {
        state.assignment[i] = boolDistrib(gen);
    }

    // инициализация счетчиков удовлетворенности
    for (int i = 0; i < clauses.size(); i++) {
        state.clauseSatisfaction[i] = computeClauseSatisfaction(clauses[i], state.assignment);
        state.isSatisfied[i] = (state.clauseSatisfaction[i] > 0);
        if (state.isSatisfied[i]) {
            state.satisfiedCount++;
        }
    }

    return state;
}



// Инкрементальный расчет breakpoint
int calcBreakpointIncremental(const WalkSATState& state,
                             const std::vector<std::vector<int>>& clauses,
                             int variable) {
    int breakpoint = 0;

    // Проверяем все клаузы, где встречается эта переменная
    for (int clauseIdx : state.varToClauses[variable]) {
        // Клауза сейчас удовлетворена, но станет неудовлетворенной после флипа?
        if (state.isSatisfied[clauseIdx] && state.clauseSatisfaction[clauseIdx] == 1) {
            breakpoint++;
        }
    }

    return breakpoint;
}

int selectVariableToFlip(std::vector<int>& zeroBreakVars,  std::map<int, int>& mapBreakpoint,
    std::vector<int> const& clause, float pNoise,  std::mt19937& gen) {

    int chosenVar = 0;
    std::uniform_real_distribution<> probDistrib(0.0, 1.0);
    if (!zeroBreakVars.empty()) {
        // случайный элемент
        std::uniform_int_distribution<> zeroDistrib(0, zeroBreakVars.size()-1);
        chosenVar = zeroBreakVars[zeroDistrib(gen)];
    }

    else if (probDistrib(gen)  <= pNoise){
        // случайный литерал из текущей клаузы
        std::uniform_int_distribution<> literalDistrib(0, clause.size()-1);
        int randomIndex = literalDistrib(gen);
        chosenVar = abs(clause[randomIndex]);
    }
    else {
        // выбираем с наименьшим breakpoint
        auto minElement = std::min_element(mapBreakpoint.begin(), mapBreakpoint.end(),
    [](const auto& a, const auto& b) {
        return a.second < b.second;});

        chosenVar = minElement->first;
    }

    return chosenVar;
}

void flipVariableIncremental(WalkSATState& state,
                           const std::vector<std::vector<int>>& clauses,
                           int variable) {
    // Флипаем переменную
    state.assignment[variable] = !state.assignment[variable];

    // Обновляем все затронутые клаузы
    for (int clauseIdx : state.varToClauses[variable]) {
        int oldSatisfaction = state.clauseSatisfaction[clauseIdx];
        bool oldIsSatisfied = state.isSatisfied[clauseIdx];

        // Пересчитываем удовлетворенность только этой клаузы
        int newSatisfaction = computeClauseSatisfaction(clauses[clauseIdx], state.assignment);
        state.clauseSatisfaction[clauseIdx] = newSatisfaction;
        state.isSatisfied[clauseIdx] = (newSatisfaction > 0);

        // Обновляем общий счетчик
        if (!oldIsSatisfied && state.isSatisfied[clauseIdx]) {
            state.satisfiedCount++;
        } else if (oldIsSatisfied && !state.isSatisfied[clauseIdx]) {
            state.satisfiedCount--;
        }
    }
}

int walkSAT(int const numVariables, int const numClauses,
    std::vector<std::vector<int>>& clauses,
    int const maxTries, int const maxFlips, float const pNoise) {

    std::vector<bool> bestAssignment;
    int bestScore = 0; // Наибольшее кол-во удовлетворенных клауз

    // Генераторы и прочее для генерации случайных чисел
    std::random_device rd;
    std::mt19937 gen(rd());


    for (int try_ = 0; try_ < maxTries; try_++ ) {
        // Инициализируем состояние для новой попытки
        WalkSATState state = initState(numVariables, clauses, gen);

        if (state.satisfiedCount > bestScore) {
            bestScore = state.satisfiedCount;
            bestAssignment = state.assignment;
        }

        // Если нашли полное решение - возвращаем
        if (bestScore == numClauses)
            return bestScore;

        for (int flip = 1; flip <= maxFlips; flip++) {
            std::vector<int> unsatisfiedClauseIndices;
            for (int i = 0; i < clauses.size(); i++) {
                if (!state.isSatisfied[i]) {
                    unsatisfiedClauseIndices.push_back(i);
                }
            }
            // Выбираем случайную неудовлетворенную клаузу
            std::uniform_int_distribution<size_t> clauseDistrib(0, unsatisfiedClauseIndices.size() - 1);
            size_t randomClauseIdx = unsatisfiedClauseIndices[clauseDistrib(gen)];
            auto& clause = clauses[randomClauseIdx];


            // Анализируем breakpoints для переменных в клаузе
            std::vector<int> zeroBreakVars;
            std::map<int, int> mapBreakpoint;

            for (int literal : clause) {
                int var = abs(literal);
                int breakpoint = calcBreakpointIncremental(state, clauses, var);
                mapBreakpoint[var] = breakpoint;
                if (breakpoint == 0) {
                    zeroBreakVars.push_back(var);
                }
            }


            // Выбор переменной для флипа
            int chosenVar = selectVariableToFlip(zeroBreakVars, mapBreakpoint, clause, pNoise, gen);

            // Переворачиваем выбранную переменную
            // Флип переменной с инкрементальным обновлением
            flipVariableIncremental(state, clauses, chosenVar);

            // Пересчитываем значения
            if (state.satisfiedCount > bestScore) {
                bestScore = state.satisfiedCount;
                bestAssignment = state.assignment;
            }

            // Если нашли полное решение - возвращаем
            if (bestScore == numClauses)
                return bestScore;

        }
    }
    return bestScore;
}


int main(int argc, char* argv[]){

    if (argc < 2) {
        fprintf(stderr, "Usage: %s [filename]\n", argv[0]);
        return 1;
    }

    std::ofstream timeFile("results.csv", std::ios::app);
    std::string fileName = argv[1];
    int numVariables, numClauses;

    /* Массив клауз. */
    std::vector<std::vector<int>> clauses = readFile(fileName, numVariables, numClauses);
    /* "Словарь" присвоений переменных. */
    std::map<int, bool> assignments;
    /* Запуск алгоритма DPLL*/
    auto start = std::chrono::high_resolution_clock::now();

    int result = simpleDPLL(numVariables, clauses, assignments);

    auto end = std::chrono::high_resolution_clock::now();
    auto duration = std::chrono::duration_cast<std::chrono::microseconds>(end - start);
    timeFile << "DPLL," << fileName << "," << numVariables << "," << clauses.size() << ","
         << result << "," << duration.count() << "\n";

    std::cout << "DPLL Result: " << result << ", Time: " << duration.count()/1000.0 << " ms\n";

    /* Запуск алгоритма WalkSAT*/
    int maxTries = 500 + (numVariables * 4);        // ~500-1500
    int maxFlips = 2000 + (numVariables * 50);      // ~2000-15000
    float pNoise = 0.3 + (numVariables / 500.0);    // ~0.3-0.8
    auto start2 = std::chrono::high_resolution_clock::now();
    int result2 = walkSAT(numVariables, numClauses, clauses, maxTries, maxFlips, pNoise) == numClauses;
    auto end2 = std::chrono::high_resolution_clock::now();
    auto duration2 = std::chrono::duration_cast<std::chrono::microseconds>(end2 - start2);
    timeFile << "walkSAT," << fileName << "," << numVariables << "," << clauses.size() << ","
         << result2 << "," << duration2.count() << "\n";

    std::cout << "walkSAT Result: " << result2 << ", Time: " << duration2.count()/1000.0 << " ms\n";

    timeFile.close();

    return 0;
}